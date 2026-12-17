-- Prove2me | Definitions.hex_1b.hex_02.Def_OAIQ844VE586
-- name    : OAIQ844VE586
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-17T08:01:16.774456+00:00
-- url     : https://prove2.me/theorems/1b024f7e-33c8-5cc4-8008-6ea227f3d10a
-- title:
--   Definitions bundle OAIQ844VE586 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 547 declarations of OpenAI's Lean: 198 definitions and 349 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3397_1_281`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3397_1_282`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3397_1_283`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3397_1_290`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3397_1_301`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3397_1_302`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3397_1_305`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3397_1_306`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3397_1_321`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3397_1_322`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3397_1_325`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3397_1_331`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3397_1_332`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3397_1_333`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3397_1_338`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3397_1_339`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3397_1_345`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3397_1_346`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3397_1_350`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3397_1_351`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3397_1_352`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3397_1_354`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3397_1_355`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3397_1_357`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3397_1_358`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3397_1_369`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3397_1_370`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3397_1_375`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3397_1_376`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3397_1_390`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3397_1_392`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3397_1_397`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3397_1_399`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3397_1_408`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3397_1_411`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3397_1_417`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3397_1_420`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3397_1_498`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3397_1_501`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3397_1_507` and 158 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Obstruction_NetworkExistence`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/NetworkExistence.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE576`, `OAIQ844VE580` and `OAIQ844VE581` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE591` and `OAIQ844VE592`.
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
import Definitions.hex_f0.hex_9b.Def_OAIQ844VE576
import Definitions.hex_f2.hex_0e.Def_OAIQ844VE580
import Definitions.hex_83.hex_93.Def_OAIQ844VE581

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_NetworkExistence
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatMstar _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN_1 _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Existence of simultaneous transports at the simulation primes

Ordinary box expansion gives a common transport from the initial box
to an intermediate box. From there, expand to the scale of the padding
list, realize the central translation, and return along the translated
expansion. At each helper the second transport agrees with the target
modulo a prime power. Both transports use integer matrices.
-/

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport

open OAI.NumberTheory.ABC Decoder Transport Real Filter

attribute [local instance] s_ne_zero

/-! ## Three scales besides those internal to `CentralTransport` -/

variable (P : ProbeParameters)

@[reducible] noncomputable def ec53021_2221_1_122 :
    Nat :=
  ec53021_2221_1_112 ec53021_2221_1_7

@[reducible] noncomputable def ec53021_2221_1_132 :
    Nat :=
  ec53021_2221_1_112 ec53021_2221_1_17

@[reducible] noncomputable def ec53021_2221_1_136 :
    Nat :=
  ec53021_2221_1_111 ec53021_2221_1_17

@[reducible] noncomputable def ec53021_2221_1_148 :
    Nat :=
  ec53021_2221_1_111 ec53021_2221_1_51

@[reducible] noncomputable def ec53021_2221_1_154 :
    Nat :=
  ec53021_2221_1_111 ec53021_2221_1_57

@[reducible] noncomputable def ec53021_2221_1_159 :
    Nat :=
  ec53021_2221_1_112 ec53021_2221_1_64

@[reducible] noncomputable def ec53021_2221_1_161 :
    Nat :=
  ec53021_2221_1_112 ec53021_2221_1_72

@[reducible] noncomputable def ec53021_2221_1_170 :
    Nat :=
  ec53021_2221_1_111 ec53021_2221_1_74

@[reducible] noncomputable def ec53021_2221_1_172 :
    Nat :=
  ec53021_2221_1_169 (nat_lit 1)

@[reducible] noncomputable def ec53021_2221_1_179 :
    Nat :=
  Nat.mul (nat_lit 69) ec53021_2221_1_172

@[reducible] noncomputable def ec53021_2221_1_183 :
    Nat :=
  ec53021_2221_1_168 ec53021_2221_1_5

@[reducible] noncomputable def ec53021_2221_1_184 :
    Nat :=
  ec53021_2221_1_111 ec53021_2221_1_77

@[reducible] noncomputable def ec53021_2221_1_185 :
    Nat :=
  Nat.add (nat_lit 0) ec53021_2221_1_171

@[reducible] noncomputable def ec53021_2221_1_191 :
    Nat :=
  ec53021_2221_1_112 ec53021_2221_1_84

@[reducible] noncomputable def ec53021_2221_1_195 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2127052736511)) ec53021_2221_1_185

@[reducible] noncomputable def ec53021_2221_1_198 :
    Nat :=
  ec53021_2221_1_169 ec53021_2221_1_38

@[reducible] noncomputable def ec53021_2221_1_203 :
    Nat :=
  ec53021_2221_1_168 ec53021_2221_1_38

@[reducible] noncomputable def ec53021_2221_1_209 :
    Nat :=
  ec53021_2221_1_169 ec53021_2221_1_54

@[reducible] noncomputable def ec53021_2221_1_210 :
    Nat :=
  ec53021_2221_1_112 ec53021_2221_1_100

@[reducible] noncomputable def ec53021_2221_1_211 :
    Nat :=
  Nat.mul (nat_lit 594) ec53021_2221_1_198

@[reducible] noncomputable def ec53021_2221_1_213 :
    Nat :=
  Nat.mul (nat_lit 5) ec53021_2221_1_200

@[reducible] noncomputable def ec53021_2221_1_214 :
    Nat :=
  Nat.mul (nat_lit 100) ec53021_2221_1_203

@[reducible] noncomputable def ec53021_2221_1_219 :
    Nat :=
  ec53021_2221_1_111 ec53021_2221_1_106

@[reducible] noncomputable def ec53021_2221_1_221 :
    Nat :=
  ec53021_2221_1_168 ec53021_2221_1_59

@[reducible] noncomputable def ec53021_2221_1_222 :
    Nat :=
  ec53021_2221_1_169 ec53021_2221_1_59

@[reducible] noncomputable def ec53021_2221_1_224 :
    Nat :=
  Nat.mul (nat_lit 6) ec53021_2221_1_222

@[reducible] noncomputable def ec53021_2221_1_225 :
    Nat :=
  Nat.mul (nat_lit 6) ec53021_2221_1_221

@[reducible] noncomputable def ec53021_2221_1_226 :
    Nat :=
  ec53021_2221_1_168 ec53021_2221_1_65

@[reducible] noncomputable def ec53021_2221_1_227 :
    Nat :=
  ec53021_2221_1_169 ec53021_2221_1_65

@[reducible] noncomputable def ec53021_2221_1_231 :
    Nat :=
  Nat.mul (nat_lit 256) ec53021_2221_1_226

@[reducible] noncomputable def ec53021_2221_1_232 :
    Nat :=
  Nat.mul (nat_lit 6) ec53021_2221_1_227

@[reducible] noncomputable def ec53021_2221_1_233 :
    Nat :=
  ec53021_2221_1_168 ec53021_2221_1_71

@[reducible] noncomputable def ec53021_2221_1_237 :
    Nat :=
  ec53021_2221_1_169 ec53021_2221_1_73

@[reducible] noncomputable def ec53021_2221_1_239 :
    Nat :=
  ec53021_2221_1_168 ec53021_2221_1_73

@[reducible] noncomputable def ec53021_2221_1_244 :
    Nat :=
  ec53021_2221_1_168 ec53021_2221_1_78

@[reducible] noncomputable def ec53021_2221_1_245 :
    Nat :=
  ec53021_2221_1_169 ec53021_2221_1_78

@[reducible] noncomputable def ec53021_2221_1_248 :
    Nat :=
  ec53021_2221_1_168 ec53021_2221_1_87

@[reducible] noncomputable def ec53021_2221_1_249 :
    Nat :=
  ec53021_2221_1_169 ec53021_2221_1_87

@[reducible] noncomputable def ec53021_2221_1_252 :
    Nat :=
  ec53021_2221_1_169 ec53021_2221_1_98

@[reducible] noncomputable def ec53021_2221_1_253 :
    Nat :=
  ec53021_2221_1_168 ec53021_2221_1_102

@[reducible] noncomputable def ec53021_2221_1_255 :
    Nat :=
  ec53021_2221_1_168 ec53021_2221_1_104

@[reducible] noncomputable def ec53021_2221_1_256 :
    Nat :=
  ec53021_2221_1_169 ec53021_2221_1_104

@[reducible] noncomputable def ec53021_2221_1_257 :
    Nat :=
  Nat.add ec53021_2221_1_136 ec53021_2221_1_148

@[reducible] noncomputable def ec53021_2221_1_258 :
    Nat :=
  ec53021_2221_1_169 ec53021_2221_1_110

@[reducible] noncomputable def ec53021_2221_1_261 :
    Nat :=
  Nat.mul (nat_lit 1000) ec53021_2221_1_258

@[reducible] noncomputable def ec53021_2221_1_267 :
    Nat :=
  ec53021_2221_1_168 ec53021_2221_1_124

@[reducible] noncomputable def ec53021_2221_1_268 :
    Nat :=
  ec53021_2221_1_168 ec53021_2221_1_134

@[reducible] noncomputable def ec53021_2221_1_270 :
    Nat :=
  Nat.add ec53021_2221_1_159 ec53021_2221_1_142

@[reducible] noncomputable def ec53021_2221_1_273 :
    Nat :=
  ec53021_2221_1_168 ec53021_2221_1_140

@[reducible] noncomputable def ec53021_2221_1_274 :
    Nat :=
  ec53021_2221_1_169 ec53021_2221_1_140

@[reducible] noncomputable def ec53021_2221_1_275 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 599)) ec53021_2221_1_270

@[reducible] noncomputable def ec53021_2221_1_276 :
    Nat :=
  Nat.add ec53021_2221_1_149 ec53021_2221_1_163

@[reducible] noncomputable def ec53021_2221_1_277 :
    Nat :=
  ec53021_2221_1_168 ec53021_2221_1_147

@[reducible] noncomputable def ec53021_2221_1_278 :
    Nat :=
  Nat.add ec53021_2221_1_191 ec53021_2221_1_122

@[reducible] noncomputable def ec53021_2221_1_279 :
    Nat :=
  ec53021_2221_1_169 ec53021_2221_1_147

@[reducible] noncomputable def ec53021_2221_1_281 :
    Nat :=
  ec53021_2221_1_169 ec53021_2221_1_156

@[reducible] noncomputable def ec53021_2221_1_287 :
    Nat :=
  ec53021_2221_1_1 ec53021_2221_1_276

@[reducible] noncomputable def ec53021_2221_1_289 :
    Nat :=
  ec53021_2221_1_168 ec53021_2221_1_158

@[reducible] noncomputable def ec53021_2221_1_290 :
    Nat :=
  Nat.add ec53021_2221_1_132 ec53021_2221_1_205

@[reducible] noncomputable def ec53021_2221_1_293 :
    Nat :=
  Nat.mul (nat_lit 196) ec53021_2221_1_281

@[reducible] noncomputable def ec53021_2221_1_298 :
    Nat :=
  ec53021_2221_1_1 ec53021_2221_1_290

@[reducible] noncomputable def ec53021_2221_1_299 :
    Nat :=
  Nat.add ec53021_2221_1_213 ec53021_2221_1_154

@[reducible] noncomputable def ec53021_2221_1_303 :
    Nat :=
  ec53021_2221_1_1 ec53021_2221_1_299

@[reducible] noncomputable def ec53021_2221_1_307 :
    Nat :=
  Nat.add ec53021_2221_1_179 ec53021_2221_1_214

@[reducible] noncomputable def ec53021_2221_1_310 :
    Nat :=
  Nat.add ec53021_2221_1_184 ec53021_2221_1_219

@[reducible] noncomputable def ec53021_2221_1_311 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 31012251647)) ec53021_2221_1_307

@[reducible] noncomputable def ec53021_2221_1_314 :
    Nat :=
  Nat.add ec53021_2221_1_198 ec53021_2221_1_221

@[reducible] noncomputable def ec53021_2221_1_317 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 930663628799)) ec53021_2221_1_314

@[reducible] noncomputable def ec53021_2221_1_318 :
    Nat :=
  Nat.add ec53021_2221_1_209 ec53021_2221_1_225

@[reducible] noncomputable def ec53021_2221_1_319 :
    Nat :=
  Nat.add ec53021_2221_1_211 ec53021_2221_1_231

@[reducible] noncomputable def ec53021_2221_1_320 :
    Nat :=
  ec53021_2221_1_8 ec53021_2221_1_318

@[reducible] noncomputable def ec53021_2221_1_321 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 3654143999)) ec53021_2221_1_319

@[reducible] noncomputable def ec53021_2221_1_323 :
    Nat :=
  Nat.add ec53021_2221_1_245 ec53021_2221_1_233

@[reducible] noncomputable def ec53021_2221_1_324 :
    Nat :=
  Nat.add ec53021_2221_1_239 ec53021_2221_1_244

@[reducible] noncomputable def ec53021_2221_1_325 :
    Nat :=
  ec53021_2221_1_10 ec53021_2221_1_323

@[reducible] noncomputable def ec53021_2221_1_327 :
    Nat :=
  Nat.add ec53021_2221_1_210 ec53021_2221_1_257

@[reducible] noncomputable def ec53021_2221_1_330 :
    Nat :=
  ec53021_2221_1_10 ec53021_2221_1_324

@[reducible] noncomputable def ec53021_2221_1_333 :
    Nat :=
  Nat.add ec53021_2221_1_278 ec53021_2221_1_170

@[reducible] noncomputable def ec53021_2221_1_336 :
    Nat :=
  ec53021_2221_1_1 ec53021_2221_1_327

@[reducible] noncomputable def ec53021_2221_1_339 :
    Nat :=
  Nat.add ec53021_2221_1_237 ec53021_2221_1_253

@[reducible] noncomputable def ec53021_2221_1_341 :
    Nat :=
  ec53021_2221_1_1 ec53021_2221_1_333

@[reducible] noncomputable def ec53021_2221_1_342 :
    Nat :=
  ec53021_2221_1_10 ec53021_2221_1_339

@[reducible] noncomputable def ec53021_2221_1_344 :
    Nat :=
  Nat.add ec53021_2221_1_293 ec53021_2221_1_183

@[reducible] noncomputable def ec53021_2221_1_345 :
    Nat :=
  Nat.add ec53021_2221_1_256 ec53021_2221_1_249

@[reducible] noncomputable def ec53021_2221_1_346 :
    Nat :=
  ec53021_2221_1_8 ec53021_2221_1_344

@[reducible] noncomputable def ec53021_2221_1_348 :
    Nat :=
  Nat.add ec53021_2221_1_252 ec53021_2221_1_255

@[reducible] noncomputable def ec53021_2221_1_349 :
    Nat :=
  ec53021_2221_1_10 ec53021_2221_1_345

@[reducible] noncomputable def ec53021_2221_1_350 :
    Nat :=
  Nat.add ec53021_2221_1_224 ec53021_2221_1_279

@[reducible] noncomputable def ec53021_2221_1_351 :
    Nat :=
  Nat.add ec53021_2221_1_261 ec53021_2221_1_248

@[reducible] noncomputable def ec53021_2221_1_352 :
    Nat :=
  ec53021_2221_1_10 ec53021_2221_1_348

@[reducible] noncomputable def ec53021_2221_1_353 :
    Nat :=
  Nat.add ec53021_2221_1_232 ec53021_2221_1_277

@[reducible] noncomputable def ec53021_2221_1_354 :
    Nat :=
  ec53021_2221_1_10 ec53021_2221_1_351

@[reducible] noncomputable def ec53021_2221_1_357 :
    Nat :=
  ec53021_2221_1_3 ec53021_2221_1_353

@[reducible] noncomputable def ec53021_2221_1_359 :
    Nat :=
  Nat.add ec53021_2221_1_161 ec53021_2221_1_310

@[reducible] noncomputable def ec53021_2221_1_360 :
    Nat :=
  ec53021_2221_1_1 ec53021_2221_1_359

@[reducible] noncomputable def ec53021_2221_1_361 :
    Nat :=
  Nat.add ec53021_2221_1_274 ec53021_2221_1_267

@[reducible] noncomputable def ec53021_2221_1_362 :
    Nat :=
  ec53021_2221_1_3 ec53021_2221_1_361

@[reducible] noncomputable def ec53021_2221_1_363 :
    Nat :=
  Nat.add ec53021_2221_1_289 ec53021_2221_1_268

@[reducible] noncomputable def ec53021_2221_1_364 :
    Nat :=
  Nat.add ec53021_2221_1_321 ec53021_2221_1_195

@[reducible] noncomputable def ec53021_2221_1_365 :
    Nat :=
  ec53021_2221_1_8 ec53021_2221_1_363

@[reducible] noncomputable def ec53021_2221_1_366 :
    Nat :=
  Nat.add ec53021_2221_1_303 ec53021_2221_1_275

@[reducible] noncomputable def ec53021_2221_1_378 :
    Nat :=
  Nat.add ec53021_2221_1_298 ec53021_2221_1_336

@[reducible] noncomputable def ec53021_2221_1_379 :
    Nat :=
  Nat.add ec53021_2221_1_350 ec53021_2221_1_273

@[reducible] noncomputable def ec53021_2221_1_380 :
    Nat :=
  ec53021_2221_1_3 ec53021_2221_1_379

@[reducible] noncomputable def ec53021_2221_1_382 :
    Nat :=
  Nat.add ec53021_2221_1_346 ec53021_2221_1_320

@[reducible] noncomputable def ec53021_2221_1_383 :
    Nat :=
  Nat.add ec53021_2221_1_287 ec53021_2221_1_366

@[reducible] noncomputable def ec53021_2221_1_385 :
    Nat :=
  Nat.add ec53021_2221_1_330 ec53021_2221_1_349

@[reducible] noncomputable def ec53021_2221_1_386 :
    Nat :=
  Nat.add ec53021_2221_1_325 ec53021_2221_1_352

@[reducible] noncomputable def ec53021_2221_1_387 :
    Nat :=
  Nat.add ec53021_2221_1_342 ec53021_2221_1_354

@[reducible] noncomputable def ec53021_2221_1_388 :
    Nat :=
  Nat.add ec53021_2221_1_341 ec53021_2221_1_360

@[reducible] noncomputable def ec53021_2221_1_392 :
    Nat :=
  Nat.add ec53021_2221_1_380 ec53021_2221_1_357

@[reducible] noncomputable def ec53021_2221_1_394 :
    Nat :=
  Nat.add ec53021_2221_1_311 ec53021_2221_1_386

@[reducible] noncomputable def ec53021_2221_1_395 :
    Nat :=
  Nat.add ec53021_2221_1_317 ec53021_2221_1_385

@[reducible] noncomputable def ec53021_2221_1_401 :
    Nat :=
  Nat.add ec53021_2221_1_365 ec53021_2221_1_382

@[reducible] noncomputable def ec53021_2221_1_404 :
    Nat :=
  Nat.add ec53021_2221_1_378 ec53021_2221_1_388

@[reducible] noncomputable def ec53021_2221_1_406 :
    Nat :=
  Nat.add ec53021_2221_1_362 ec53021_2221_1_392

@[reducible] noncomputable def ec53021_2221_1_407 :
    Nat :=
  Nat.add ec53021_2221_1_364 ec53021_2221_1_394

theorem ec53021_2221_1_426 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2221_1_411 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53021_2221_1_18 P)) ec53021_2221_1_200 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2221_1_411 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (ec53021_2221_1_18 P))) (Nat.mul n ec53021_2221_1_200) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_422 P (ec53021_2221_1_18 P) ec53021_2221_1_200

@[reducible] noncomputable def ec53021_2221_1_429 :
    Nat :=
  Nat.add ec53021_2221_1_383 ec53021_2221_1_404

@[reducible] noncomputable def ec53021_2221_1_431 :
    Nat :=
  Nat.add ec53021_2221_1_401 ec53021_2221_1_395

@[reducible] noncomputable def ec53021_2221_1_432 :
    Nat :=
  Nat.add ec53021_2221_1_387 ec53021_2221_1_406

@[reducible] noncomputable def ec53021_2221_1_435 :
    Nat :=
  Nat.add ec53021_2221_1_397 ec53021_2221_1_425

@[reducible] noncomputable def ec53021_2221_1_446 :
    Nat :=
  Nat.add ec53021_2221_1_407 ec53021_2221_1_431

@[reducible] noncomputable def ec53021_2221_1_465 :
    Nat :=
  Nat.add ec53021_2221_1_432 ec53021_2221_1_435

theorem ec53021_2221_1_485 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2221_1_411 P) ec53021_2221_1_29 ec53021_2221_1_163 → @Eq.{1} Real ec53021_2221_1_16 ec53021_2221_1_29 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_411 P) (Nat.add ec53021_2221_1_149 ec53021_2221_1_163) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_421 P ec53021_2221_1_16 ec53021_2221_1_29 ec53021_2221_1_149 ec53021_2221_1_163 (ec53021_2221_1_409 P ec53021_2221_1_51 ec53021_2221_1_16 (ec53021_2221_1_271 P) (ec53021_2221_1_479 P))

theorem ec53021_2221_1_489 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2221_1_411 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec53021_2221_1_88) (Nat.mul (nat_lit 100) ec53021_2221_1_142) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_417 P ec53021_2221_1_88 ec53021_2221_1_142 (nat_lit 100) (ec53021_2221_1_484 P)

theorem ec53021_2221_1_490 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2221_1_411 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 9) ec53021_2221_1_88)) (Nat.mul (nat_lit 9) ec53021_2221_1_141) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_422 P ec53021_2221_1_88 ec53021_2221_1_141 (nat_lit 9) (ec53021_2221_1_483 P)

theorem ec53021_2221_1_491 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec53021_2221_1_93 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 200) (ec53021_2221_1_18 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_411 P) (Nat.add ec53021_2221_1_180 ec53021_2221_1_216) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_421 P (ec53021_2221_1_93 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 200) (ec53021_2221_1_18 P)) ec53021_2221_1_180 ec53021_2221_1_216 (ec53021_2221_1_409 P ec53021_2221_1_77 (ec53021_2221_1_93 P) (ec53021_2221_1_390 P) (ec53021_2221_1_473 P)) (ec53021_2221_1_417 P (ec53021_2221_1_18 P) ec53021_2221_1_205 (nat_lit 200) (ec53021_2221_1_469 P))

theorem ec53021_2221_1_492 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_411 P) (Nat.add ec53021_2221_1_180 ec53021_2221_1_216) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_491 P (ec53021_2221_1_68 P).2.1

theorem ec53021_2221_1_493 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec53021_2221_1_101 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53021_2221_1_92 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_411 P) (Nat.add ec53021_2221_1_220 ec53021_2221_1_155) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_421 P (ec53021_2221_1_101 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53021_2221_1_92 P)) ec53021_2221_1_220 ec53021_2221_1_155 (ec53021_2221_1_409 P ec53021_2221_1_106 (ec53021_2221_1_101 P) (ec53021_2221_1_402 P) (ec53021_2221_1_408 P)) (ec53021_2221_1_409 P ec53021_2221_1_57 (ec53021_2221_1_92 P) (ec53021_2221_1_300 P) (ec53021_2221_1_478 P))

theorem ec53021_2221_1_494 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_411 P) (Nat.add ec53021_2221_1_220 ec53021_2221_1_155) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_493 P (ec53021_2221_1_90 P).1

theorem ec53021_2221_1_498 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2221_1_411 P) ec53021_2221_1_16 ec53021_2221_1_148 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2221_1_411 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_2221_1_33 P) ec53021_2221_1_16) (Nat.add ec53021_2221_1_136 ec53021_2221_1_148) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_419 P (ec53021_2221_1_33 P) ec53021_2221_1_16 ec53021_2221_1_136 ec53021_2221_1_148 (ec53021_2221_1_488 P)

theorem ec53021_2221_1_499 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2221_1_411 P) (ec53021_2221_1_18 P) ec53021_2221_1_205 → @LE.le.{0} Real Real.instLE (ec53021_2221_1_33 P) (ec53021_2221_1_18 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_411 P) (Nat.add ec53021_2221_1_132 ec53021_2221_1_205) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_414 P (ec53021_2221_1_33 P) (ec53021_2221_1_18 P) ec53021_2221_1_132 ec53021_2221_1_205 (ec53021_2221_1_486 P)

theorem ec53021_2221_1_500 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_411 P) (Nat.mul (Nat.succ (nat_lit 99)) ec53021_2221_1_306) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_416 P ec53021_2221_1_306 Bool.false (nat_lit 99) (ec53021_2221_1_492 P)

theorem ec53021_2221_1_501 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_411 P) (Nat.mul (Nat.succ (nat_lit 99)) ec53021_2221_1_302) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_416 P ec53021_2221_1_302 Bool.false (nat_lit 99) (ec53021_2221_1_494 P)

theorem ec53021_2221_1_507 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_411 P) ec53021_2221_1_313 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_411 P) (Nat.add ec53021_2221_1_312 ec53021_2221_1_313) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_418 P ec53021_2221_1_312 ec53021_2221_1_313 Bool.false Bool.false (ec53021_2221_1_500 P)

theorem ec53021_2221_1_508 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2221_1_411 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec53021_2221_1_30)) (Nat.mul (nat_lit 69) ec53021_2221_1_116) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_422 P ec53021_2221_1_30 ec53021_2221_1_116 (nat_lit 69) (ec53021_2221_1_505 P)

theorem ec53021_2221_1_509 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_411 P) ec53021_2221_1_296 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_411 P) (Nat.add ec53021_2221_1_304 ec53021_2221_1_296) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_418 P ec53021_2221_1_304 ec53021_2221_1_296 Bool.false Bool.false (ec53021_2221_1_501 P)

theorem ec53021_2221_1_510 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53021_2221_1_30 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_411 P) (Nat.add (nat_lit 0) ec53021_2221_1_117) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_420 P OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53021_2221_1_30 (nat_lit 0) ec53021_2221_1_117 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec53021_2221_1_411 P)) (ec53021_2221_1_506 P)

theorem ec53021_2221_1_511 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_411 P) (Nat.add (nat_lit 0) ec53021_2221_1_117) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_510 P OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

theorem ec53021_2221_1_512 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2221_1_411 P) ec53021_2221_1_97 ec53021_2221_1_146 → @LT.lt.{0} Real Real.instLT ec53021_2221_1_42 ec53021_2221_1_97 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_411 P) (Nat.add ec53021_2221_1_123 ec53021_2221_1_146) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_420 P ec53021_2221_1_42 ec53021_2221_1_97 ec53021_2221_1_123 ec53021_2221_1_146 (ec53021_2221_1_508 P)

theorem ec53021_2221_1_513 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2221_1_449 P) ec53021_2221_1_107 ec53021_2221_1_267 → @Eq.{1} Real ec53021_2221_1_107 ec53021_2221_1_14 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_449 P) (Nat.add ec53021_2221_1_274 ec53021_2221_1_267) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_454 P ec53021_2221_1_14 ec53021_2221_1_107 ec53021_2221_1_274 ec53021_2221_1_267 (ec53021_2221_1_503 P)

theorem ec53021_2221_1_514 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_411 P) (Nat.mul (Nat.succ (nat_lit 206)) ec53021_2221_1_125) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_416 P ec53021_2221_1_125 Bool.true (nat_lit 206) (ec53021_2221_1_511 P)

theorem ec53021_2221_1_515 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec53021_2221_1_92 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (ec53021_2221_1_18 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_411 P) (Nat.add ec53021_2221_1_213 ec53021_2221_1_154) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_413 P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (ec53021_2221_1_18 P)) (ec53021_2221_1_92 P) ec53021_2221_1_213 ec53021_2221_1_154 (ec53021_2221_1_426 P (nat_lit 5) (ec53021_2221_1_467 P)) (ec53021_2221_1_412 P ec53021_2221_1_57 (ec53021_2221_1_92 P) (ec53021_2221_1_300 P) (ec53021_2221_1_478 P))

theorem ec53021_2221_1_516 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_411 P) (Nat.add ec53021_2221_1_213 ec53021_2221_1_154) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_515 P (ec53021_2221_1_67 P).2.1

theorem ec53021_2221_1_517 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_411 P) ec53021_2221_1_260 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_411 P) (Nat.add ec53021_2221_1_137 ec53021_2221_1_260) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_418 P ec53021_2221_1_137 ec53021_2221_1_260 Bool.true Bool.true (ec53021_2221_1_514 P)

theorem ec53021_2221_1_521 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_411 P) (Nat.mul (Nat.succ (nat_lit 99)) ec53021_2221_1_299) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_416 P ec53021_2221_1_299 Bool.false (nat_lit 99) (ec53021_2221_1_516 P)

theorem ec53021_2221_1_522 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (ec53021_2221_1_33 P) (ec53021_2221_1_18 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_411 P) (Nat.add ec53021_2221_1_132 ec53021_2221_1_205) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_499 P (ec53021_2221_1_469 P)

theorem ec53021_2221_1_523 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_411 P) ec53021_2221_1_275 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_411 P) (Nat.add ec53021_2221_1_303 ec53021_2221_1_275) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_418 P ec53021_2221_1_303 ec53021_2221_1_275 Bool.false Bool.false (ec53021_2221_1_521 P)

theorem ec53021_2221_1_524 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2221_1_449 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53021_2221_1_89 P)) ec53021_2221_1_186 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2221_1_449 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_2221_1_138 P) (ec53021_2221_1_89 P))) (Nat.add ec53021_2221_1_269 ec53021_2221_1_186) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_456 P (ec53021_2221_1_138 P) (ec53021_2221_1_89 P) ec53021_2221_1_269 ec53021_2221_1_186 (ec53021_2221_1_518 P)

theorem ec53021_2221_1_525 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec53021_2221_1_194 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_2221_1_93 P) (ec53021_2221_1_101 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_411 P) (Nat.add ec53021_2221_1_161 ec53021_2221_1_310) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_421 P (ec53021_2221_1_194 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_2221_1_93 P) (ec53021_2221_1_101 P)) ec53021_2221_1_161 ec53021_2221_1_310 (ec53021_2221_1_409 P ec53021_2221_1_72 (ec53021_2221_1_194 P) (ec53021_2221_1_358 P) (ec53021_2221_1_475 P)) (ec53021_2221_1_419 P (ec53021_2221_1_93 P) (ec53021_2221_1_101 P) ec53021_2221_1_184 ec53021_2221_1_219 (ec53021_2221_1_412 P ec53021_2221_1_77 (ec53021_2221_1_93 P) (ec53021_2221_1_390 P) (ec53021_2221_1_473 P)) (ec53021_2221_1_412 P ec53021_2221_1_106 (ec53021_2221_1_101 P) (ec53021_2221_1_402 P) (ec53021_2221_1_408 P)))

theorem ec53021_2221_1_526 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec53021_2221_1_89 P) (ec53021_2221_1_36 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_411 P) (Nat.add ec53021_2221_1_215 ec53021_2221_1_126) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_413 P (ec53021_2221_1_36 P) (ec53021_2221_1_89 P) ec53021_2221_1_215 ec53021_2221_1_126 (ec53021_2221_1_426 P (nat_lit 196) (ec53021_2221_1_467 P)) (ec53021_2221_1_495 P)

theorem ec53021_2221_1_527 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_411 P) (Nat.add ec53021_2221_1_215 ec53021_2221_1_126) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_526 P (ec53021_2221_1_69 P)

theorem ec53021_2221_1_528 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_411 P) (Nat.add ec53021_2221_1_132 ec53021_2221_1_205) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_522 P (ec53021_2221_1_444 P)

theorem ec53021_2221_1_529 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2221_1_411 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_2221_1_138 P) (ec53021_2221_1_89 P))) (Nat.add ec53021_2221_1_191 ec53021_2221_1_122) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_415 P (ec53021_2221_1_138 P) (ec53021_2221_1_89 P) ec53021_2221_1_191 ec53021_2221_1_122 (ec53021_2221_1_409 P ec53021_2221_1_84 (ec53021_2221_1_138 P) (ec53021_2221_1_391 P) (ec53021_2221_1_468 P)) (ec53021_2221_1_496 P)

theorem ec53021_2221_1_533 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_411 P) (Nat.mul (Nat.succ (nat_lit 99)) ec53021_2221_1_292) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_416 P ec53021_2221_1_292 Bool.false (nat_lit 99) (ec53021_2221_1_527 P)

theorem ec53021_2221_1_534 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_411 P) (Nat.mul (Nat.succ (nat_lit 99)) ec53021_2221_1_290) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_416 P ec53021_2221_1_290 Bool.false (nat_lit 99) (ec53021_2221_1_528 P)

theorem ec53021_2221_1_535 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2221_1_411 P) (ec53021_2221_1_240 P) ec53021_2221_1_170 → @Eq.{1} Real (ec53021_2221_1_240 P) (ec53021_2221_1_228 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_411 P) (Nat.add ec53021_2221_1_278 ec53021_2221_1_170) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_413 P (ec53021_2221_1_228 P) (ec53021_2221_1_240 P) ec53021_2221_1_278 ec53021_2221_1_170 (ec53021_2221_1_529 P)

theorem ec53021_2221_1_536 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_411 P) ec53021_2221_1_336 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_411 P) (Nat.add ec53021_2221_1_298 ec53021_2221_1_336) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_418 P ec53021_2221_1_298 ec53021_2221_1_336 Bool.false Bool.false (ec53021_2221_1_534 P)

theorem ec53021_2221_1_537 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2221_1_411 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_2221_1_240 P) ec53021_2221_1_99)) (Nat.add ec53021_2221_1_173 ec53021_2221_1_151) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_415 P (ec53021_2221_1_240 P) ec53021_2221_1_99 ec53021_2221_1_173 ec53021_2221_1_151 (ec53021_2221_1_409 P ec53021_2221_1_74 (ec53021_2221_1_240 P) (ec53021_2221_1_377 P) (ec53021_2221_1_474 P)) (ec53021_2221_1_490 P)

theorem ec53021_2221_1_538 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2221_1_449 P) (ec53021_2221_1_33 P) ec53021_2221_1_193 → @LE.le.{0} Real Real.instLE ec53021_2221_1_107 (ec53021_2221_1_33 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_449 P) (Nat.add ec53021_2221_1_265 ec53021_2221_1_193) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_461 P ec53021_2221_1_107 (ec53021_2221_1_33 P) ec53021_2221_1_265 ec53021_2221_1_193 (ec53021_2221_1_531 P)

theorem ec53021_2221_1_539 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real ec53021_2221_1_16 ec53021_2221_1_29 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_411 P) (Nat.add ec53021_2221_1_149 ec53021_2221_1_163) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_485 P (ec53021_2221_1_417 P ec53021_2221_1_13 ec53021_2221_1_157 (nat_lit 6) (ec53021_2221_1_412 P ec53021_2221_1_64 ec53021_2221_1_13 (ec53021_2221_1_331 P) (ec53021_2221_1_477 P)))

theorem ec53021_2221_1_540 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_411 P) (Nat.add ec53021_2221_1_149 ec53021_2221_1_163) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_539 P ec53021_2221_1_43

theorem ec53021_2221_1_541 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real ec53021_2221_1_13 ec53021_2221_1_88 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_411 P) (Nat.add ec53021_2221_1_159 ec53021_2221_1_142) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_421 P ec53021_2221_1_13 ec53021_2221_1_88 ec53021_2221_1_159 ec53021_2221_1_142 (ec53021_2221_1_409 P ec53021_2221_1_64 ec53021_2221_1_13 (ec53021_2221_1_331 P) (ec53021_2221_1_477 P)) (ec53021_2221_1_484 P)

theorem ec53021_2221_1_542 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_411 P) (Nat.add ec53021_2221_1_159 ec53021_2221_1_142) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_541 P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false)

theorem ec53021_2221_1_543 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2221_1_411 P) (ec53021_2221_1_194 P) ec53021_2221_1_165 → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_2221_1_240 P) ec53021_2221_1_99) (ec53021_2221_1_194 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_411 P) (Nat.add ec53021_2221_1_283 ec53021_2221_1_165) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_414 P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_2221_1_240 P) ec53021_2221_1_99) (ec53021_2221_1_194 P) ec53021_2221_1_283 ec53021_2221_1_165 (ec53021_2221_1_537 P)

theorem ec53021_2221_1_544 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_411 P) (Nat.add ec53021_2221_1_161 ec53021_2221_1_310) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_525 P ((ec53021_2221_1_160 P).2.2.2.2.2.2.2.2.2.2.1 ((ec53021_2221_1_160 P).1 ((ec53021_2221_1_68 P).1 (ec53021_2221_1_445 P)) ((ec53021_2221_1_90 P).2.1 ((ec53021_2221_1_67 P).1 (ec53021_2221_1_445 P)))))

theorem ec53021_2221_1_548 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_411 P) (Nat.mul (Nat.succ (nat_lit 99)) ec53021_2221_1_276) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_416 P ec53021_2221_1_276 Bool.false (nat_lit 99) (ec53021_2221_1_540 P)

theorem ec53021_2221_1_549 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_411 P) (Nat.mul (Nat.succ (nat_lit 599)) ec53021_2221_1_270) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_416 P ec53021_2221_1_270 Bool.false (nat_lit 599) (ec53021_2221_1_542 P)

theorem ec53021_2221_1_550 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_411 P) (Nat.mul (Nat.succ (nat_lit 99)) ec53021_2221_1_359) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_416 P ec53021_2221_1_359 Bool.false (nat_lit 99) (ec53021_2221_1_544 P)

theorem ec53021_2221_1_551 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_411 P) ec53021_2221_1_366 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_411 P) (Nat.add ec53021_2221_1_287 ec53021_2221_1_366) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_418 P ec53021_2221_1_287 ec53021_2221_1_366 Bool.false Bool.false (ec53021_2221_1_548 P)

theorem ec53021_2221_1_552 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2221_1_449 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec53021_2221_1_240 P))) (Nat.mul (nat_lit 65536) ec53021_2221_1_262) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_455 P (ec53021_2221_1_240 P) ec53021_2221_1_262 (nat_lit 65536) (ec53021_2221_1_546 P)

theorem ec53021_2221_1_553 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2221_1_411 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_2221_1_33 P) ec53021_2221_1_16) (Nat.add ec53021_2221_1_136 ec53021_2221_1_148) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_498 P (ec53021_2221_1_412 P ec53021_2221_1_51 ec53021_2221_1_16 (ec53021_2221_1_271 P) (ec53021_2221_1_479 P))

theorem ec53021_2221_1_557 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec53021_2221_1_138 P) (ec53021_2221_1_130 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_449 P) (Nat.add ec53021_2221_1_289 ec53021_2221_1_268) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_454 P (ec53021_2221_1_130 P) (ec53021_2221_1_138 P) ec53021_2221_1_289 ec53021_2221_1_268 (ec53021_2221_1_453 P (ec53021_2221_1_120 P) ec53021_2221_1_289 (ec53021_2221_1_448 P ec53021_2221_1_158 (ec53021_2221_1_120 P) (ec53021_2221_1_440 P) (ec53021_2221_1_447 P))) (ec53021_2221_1_519 P)

theorem ec53021_2221_1_558 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_449 P) (Nat.add ec53021_2221_1_289 ec53021_2221_1_268) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_557 P (ec53021_2221_1_128 P)

theorem ec53021_2221_1_559 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_411 P) (Nat.add ec53021_2221_1_312 ec53021_2221_1_313) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_507 P (ec53021_2221_1_416 P ec53021_2221_1_309 Bool.false (nat_lit 99) (ec53021_2221_1_413 P (ec53021_2221_1_130 P) (ec53021_2221_1_138 P) ec53021_2221_1_212 ec53021_2221_1_190 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec53021_2221_1_411 P) (ec53021_2221_1_120 P) ec53021_2221_1_212 (ec53021_2221_1_412 P ec53021_2221_1_100 (ec53021_2221_1_120 P) (ec53021_2221_1_400 P) (ec53021_2221_1_464 P))) (ec53021_2221_1_412 P ec53021_2221_1_84 (ec53021_2221_1_138 P) (ec53021_2221_1_391 P) (ec53021_2221_1_468 P)) (ec53021_2221_1_128 P)))

theorem ec53021_2221_1_560 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2221_1_449 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_2221_1_230 P) ec53021_2221_1_44) ec53021_2221_1_322 → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec53021_2221_1_240 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_2221_1_230 P) ec53021_2221_1_44) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_449 P) (Nat.add ec53021_2221_1_266 ec53021_2221_1_322) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_460 P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec53021_2221_1_240 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_2221_1_230 P) ec53021_2221_1_44) ec53021_2221_1_266 ec53021_2221_1_322 (ec53021_2221_1_552 P)

theorem ec53021_2221_1_561 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_411 P) ec53021_2221_1_367 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_411 P) (Nat.add ec53021_2221_1_376 ec53021_2221_1_367) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_418 P ec53021_2221_1_376 ec53021_2221_1_367 Bool.false Bool.false (ec53021_2221_1_559 P)

theorem ec53021_2221_1_562 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2221_1_449 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec53021_2221_1_230 P))) (Nat.mul (nat_lit 1000) ec53021_2221_1_258) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_455 P (ec53021_2221_1_230 P) ec53021_2221_1_258 (nat_lit 1000) (ec53021_2221_1_555 P)

theorem ec53021_2221_1_563 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2221_1_449 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 512) (ec53021_2221_1_230 P)) (Nat.mul (nat_lit 512) ec53021_2221_1_259) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_457 P (ec53021_2221_1_230 P) ec53021_2221_1_259 (nat_lit 512) (ec53021_2221_1_554 P)

theorem ec53021_2221_1_564 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2221_1_449 P) ec53021_2221_1_44 ec53021_2221_1_182 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2221_1_449 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_2221_1_230 P) ec53021_2221_1_44) (Nat.add ec53021_2221_1_259 ec53021_2221_1_182) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_462 P (ec53021_2221_1_230 P) ec53021_2221_1_44 ec53021_2221_1_259 ec53021_2221_1_182 (ec53021_2221_1_554 P)

theorem ec53021_2221_1_565 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_449 P) (Nat.mul (Nat.succ (nat_lit 799539199)) ec53021_2221_1_363) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_459 P ec53021_2221_1_363 Bool.false (nat_lit 799539199) (ec53021_2221_1_558 P)

theorem ec53021_2221_1_569 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec53021_2221_1_42 ec53021_2221_1_97 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_411 P) (Nat.add ec53021_2221_1_123 ec53021_2221_1_146) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_512 P (ec53021_2221_1_489 P)

theorem ec53021_2221_1_570 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_411 P) (Nat.add ec53021_2221_1_123 ec53021_2221_1_146) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_569 P OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1

theorem ec53021_2221_1_571 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec53021_2221_1_240 P) (ec53021_2221_1_228 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_411 P) (Nat.add ec53021_2221_1_278 ec53021_2221_1_170) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_535 P (ec53021_2221_1_412 P ec53021_2221_1_74 (ec53021_2221_1_240 P) (ec53021_2221_1_377 P) (ec53021_2221_1_474 P))

theorem ec53021_2221_1_572 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec53021_2221_1_120 P) (ec53021_2221_1_63 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_411 P) (Nat.add ec53021_2221_1_210 ec53021_2221_1_257) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_421 P (ec53021_2221_1_120 P) (ec53021_2221_1_63 P) ec53021_2221_1_210 ec53021_2221_1_257 (ec53021_2221_1_409 P ec53021_2221_1_100 (ec53021_2221_1_120 P) (ec53021_2221_1_400 P) (ec53021_2221_1_464 P)) (ec53021_2221_1_553 P)

theorem ec53021_2221_1_573 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_411 P) (Nat.mul (Nat.succ (nat_lit 2)) ec53021_2221_1_254) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_416 P ec53021_2221_1_254 Bool.true (nat_lit 2) (ec53021_2221_1_570 P)

theorem ec53021_2221_1_574 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2221_1_449 P) (ec53021_2221_1_284 P) ec53021_2221_1_248 → @Eq.{1} Real (ec53021_2221_1_284 P) (ec53021_2221_1_235 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_449 P) (Nat.add ec53021_2221_1_261 ec53021_2221_1_248) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_454 P (ec53021_2221_1_235 P) (ec53021_2221_1_284 P) ec53021_2221_1_261 ec53021_2221_1_248 (ec53021_2221_1_562 P)

theorem ec53021_2221_1_575 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_449 P) ec53021_2221_1_382 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_449 P) (Nat.add ec53021_2221_1_365 ec53021_2221_1_382) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_452 P ec53021_2221_1_365 ec53021_2221_1_382 Bool.false Bool.false (ec53021_2221_1_565 P)

theorem ec53021_2221_1_576 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2221_1_449 P) (ec53021_2221_1_286 P) ec53021_2221_1_249 → @Eq.{1} Real (ec53021_2221_1_294 P) (ec53021_2221_1_286 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_449 P) (Nat.add ec53021_2221_1_256 ec53021_2221_1_249) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_458 P (ec53021_2221_1_294 P) (ec53021_2221_1_286 P) ec53021_2221_1_256 ec53021_2221_1_249 (ec53021_2221_1_567 P)

theorem ec53021_2221_1_577 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_411 P) (Nat.add ec53021_2221_1_210 ec53021_2221_1_257) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_572 P (ec53021_2221_1_463 P)

theorem ec53021_2221_1_581 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_2221_1_240 P) ec53021_2221_1_99) (ec53021_2221_1_194 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_411 P) (Nat.add ec53021_2221_1_283 ec53021_2221_1_165) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_543 P (ec53021_2221_1_412 P ec53021_2221_1_72 (ec53021_2221_1_194 P) (ec53021_2221_1_358 P) (ec53021_2221_1_475 P))

theorem ec53021_2221_1_582 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_411 P) (Nat.mul (Nat.succ (nat_lit 99)) ec53021_2221_1_327) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_416 P ec53021_2221_1_327 Bool.false (nat_lit 99) (ec53021_2221_1_577 P)

theorem ec53021_2221_1_586 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 31588559104348) ec53021_2221_1_164 (ec53021_2221_1_442 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53021_2221_1_187 P)) (ec53021_2221_1_169 ec53021_2221_1_102) → ∀ (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 31588559104348) ec53021_2221_1_164 (Nat.add (Nat.add ec53021_2221_1_446 ec53021_2221_1_465) (Nat.mul (Nat.succ n) (Nat.add (ec53021_2221_1_169 ec53021_2221_1_102) (Nat.mul (nat_lit 512) ec53021_2221_1_259))))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 31588559104348) ec53021_2221_1_164 (ec53021_2221_1_442 P)) (Nat.add ec53021_2221_1_446 ec53021_2221_1_465) s → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 512) (ec53021_2221_1_230 P)) (ec53021_2221_1_187 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 31588559104348) ec53021_2221_1_164 (ec53021_2221_1_442 P) (Nat.add ec53021_2221_1_446 ec53021_2221_1_465) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 512) (ec53021_2221_1_230 P)) (ec53021_2221_1_187 P) (Nat.mul (nat_lit 512) ec53021_2221_1_259) (ec53021_2221_1_169 ec53021_2221_1_102) (ec53021_2221_1_563 P)

theorem ec53021_2221_1_587 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_411 P) (Nat.add ec53021_2221_1_278 ec53021_2221_1_170) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_571 P (ec53021_2221_1_472 P)

theorem ec53021_2221_1_588 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_411 P) (Nat.mul (Nat.succ (nat_lit 99)) ec53021_2221_1_333) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_416 P ec53021_2221_1_333 Bool.false (nat_lit 99) (ec53021_2221_1_587 P)

theorem ec53021_2221_1_589 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2221_1_449 P) (ec53021_2221_1_294 P) ec53021_2221_1_255 → @Eq.{1} Real (ec53021_2221_1_297 P) (ec53021_2221_1_294 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_449 P) (Nat.add ec53021_2221_1_252 ec53021_2221_1_255) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_458 P (ec53021_2221_1_297 P) (ec53021_2221_1_294 P) ec53021_2221_1_252 ec53021_2221_1_255 (ec53021_2221_1_583 P)

theorem ec53021_2221_1_593 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_411 P) (Nat.add ec53021_2221_1_304 ec53021_2221_1_296) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_509 P (ec53021_2221_1_533 P)

theorem ec53021_2221_1_594 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_411 P) ec53021_2221_1_360 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_411 P) (Nat.add ec53021_2221_1_341 ec53021_2221_1_360) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_418 P ec53021_2221_1_341 ec53021_2221_1_360 Bool.false Bool.false (ec53021_2221_1_588 P)

theorem ec53021_2221_1_595 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real ec53021_2221_1_107 ec53021_2221_1_14 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_449 P) (Nat.add ec53021_2221_1_274 ec53021_2221_1_267) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_513 P (ec53021_2221_1_532 P)

theorem ec53021_2221_1_596 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_449 P) (Nat.add ec53021_2221_1_274 ec53021_2221_1_267) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_595 P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.false ec53021_2221_1_103 Bool.false (nat_lit 1000000) (nat_lit 1) ec53021_2221_1_96)

theorem ec53021_2221_1_600 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_449 P) (Nat.mul (Nat.succ (nat_lit 155910143999)) ec53021_2221_1_361) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_459 P ec53021_2221_1_361 Bool.false (nat_lit 155910143999) (ec53021_2221_1_596 P)

theorem ec53021_2221_1_601 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2221_1_449 P) (ec53021_2221_1_250 P) ec53021_2221_1_233 → @Eq.{1} Real (ec53021_2221_1_250 P) (ec53021_2221_1_243 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_449 P) (Nat.add ec53021_2221_1_245 ec53021_2221_1_233) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_454 P (ec53021_2221_1_243 P) (ec53021_2221_1_250 P) ec53021_2221_1_245 ec53021_2221_1_233 (ec53021_2221_1_597 P)

theorem ec53021_2221_1_605 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_449 P) ec53021_2221_1_392 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_449 P) (Nat.add ec53021_2221_1_362 ec53021_2221_1_392) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_452 P ec53021_2221_1_362 ec53021_2221_1_392 Bool.false Bool.false (ec53021_2221_1_600 P)

theorem ec53021_2221_1_606 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2221_1_449 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53021_2221_1_236 P))) ec53021_2221_1_239 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_453 P (ec53021_2221_1_236 P) ec53021_2221_1_239 (ec53021_2221_1_602 P)

theorem ec53021_2221_1_610 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2221_1_449 P) (ec53021_2221_1_187 P) ec53021_2221_1_253 → @Eq.{1} Real (ec53021_2221_1_236 P) (ec53021_2221_1_187 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_449 P) (Nat.add ec53021_2221_1_237 ec53021_2221_1_253) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_458 P (ec53021_2221_1_236 P) (ec53021_2221_1_187 P) ec53021_2221_1_237 ec53021_2221_1_253 (ec53021_2221_1_604 P)

theorem ec53021_2221_1_611 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_411 P) (Nat.add ec53021_2221_1_303 ec53021_2221_1_275) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_523 P (ec53021_2221_1_549 P)

theorem ec53021_2221_1_615 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2221_1_449 P) (ec53021_2221_1_243 P) ec53021_2221_1_244 → @Eq.{1} Real (ec53021_2221_1_243 P) (ec53021_2221_1_241 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_449 P) (Nat.add ec53021_2221_1_239 ec53021_2221_1_244) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_454 P (ec53021_2221_1_241 P) (ec53021_2221_1_243 P) ec53021_2221_1_239 ec53021_2221_1_244 (ec53021_2221_1_606 P)

theorem ec53021_2221_1_616 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2221_1_449 P) (ec53021_2221_1_297 P) ec53021_2221_1_251 → @LT.lt.{0} Real Real.instLT (ec53021_2221_1_250 P) (ec53021_2221_1_297 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_449 P) (Nat.add ec53021_2221_1_229 ec53021_2221_1_251) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_460 P (ec53021_2221_1_250 P) (ec53021_2221_1_297 P) ec53021_2221_1_229 ec53021_2221_1_251 (ec53021_2221_1_609 P)

theorem ec53021_2221_1_617 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2221_1_449 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec53021_2221_1_15)) (Nat.mul (nat_lit 6) ec53021_2221_1_227) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_455 P ec53021_2221_1_15 ec53021_2221_1_227 (nat_lit 6) (ec53021_2221_1_614 P)

theorem ec53021_2221_1_618 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2221_1_449 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec53021_2221_1_15) (Nat.mul (nat_lit 256) ec53021_2221_1_226) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_457 P ec53021_2221_1_15 ec53021_2221_1_226 (nat_lit 256) (ec53021_2221_1_613 P)

theorem ec53021_2221_1_622 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_411 P) (Nat.add ec53021_2221_1_137 ec53021_2221_1_260) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_517 P (ec53021_2221_1_573 P)

theorem ec53021_2221_1_623 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2221_1_449 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec53021_2221_1_13) (Nat.mul (nat_lit 6) ec53021_2221_1_221) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_457 P ec53021_2221_1_13 ec53021_2221_1_221 (nat_lit 6) (ec53021_2221_1_621 P)

theorem ec53021_2221_1_624 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2221_1_449 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec53021_2221_1_13)) (Nat.mul (nat_lit 6) ec53021_2221_1_222) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_455 P ec53021_2221_1_13 ec53021_2221_1_222 (nat_lit 6) (ec53021_2221_1_619 P)

theorem ec53021_2221_1_628 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2221_1_449 P) ec53021_2221_1_12 ec53021_2221_1_277 → @Eq.{1} Real ec53021_2221_1_12 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec53021_2221_1_15) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_449 P) (Nat.add ec53021_2221_1_232 ec53021_2221_1_277) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_454 P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec53021_2221_1_15) ec53021_2221_1_12 ec53021_2221_1_232 ec53021_2221_1_277 (ec53021_2221_1_617 P)

theorem ec53021_2221_1_632 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2221_1_449 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53021_2221_1_12) ec53021_2221_1_279 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2221_1_449 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec53021_2221_1_29 ec53021_2221_1_12)) (Nat.add ec53021_2221_1_224 ec53021_2221_1_279) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_456 P ec53021_2221_1_29 ec53021_2221_1_12 ec53021_2221_1_224 ec53021_2221_1_279 (ec53021_2221_1_624 P)

theorem ec53021_2221_1_633 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2221_1_449 P) ec53021_2221_1_29 ec53021_2221_1_225 → @Eq.{1} Real ec53021_2221_1_16 ec53021_2221_1_29 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_449 P) (Nat.add ec53021_2221_1_209 ec53021_2221_1_225) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_458 P ec53021_2221_1_16 ec53021_2221_1_29 ec53021_2221_1_209 ec53021_2221_1_225 (ec53021_2221_1_627 P)

theorem ec53021_2221_1_637 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2221_1_449 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec53021_2221_1_88)) (Nat.mul (nat_lit 594) ec53021_2221_1_198) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_455 P ec53021_2221_1_88 ec53021_2221_1_198 (nat_lit 594) (ec53021_2221_1_630 P)

theorem ec53021_2221_1_638 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2221_1_449 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec53021_2221_1_88) (Nat.mul (nat_lit 100) ec53021_2221_1_203) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_457 P ec53021_2221_1_88 ec53021_2221_1_203 (nat_lit 100) (ec53021_2221_1_629 P)

theorem ec53021_2221_1_639 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2221_1_449 P) ec53021_2221_1_13 ec53021_2221_1_221 → @Eq.{1} Real ec53021_2221_1_13 ec53021_2221_1_88 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_449 P) (Nat.add ec53021_2221_1_198 ec53021_2221_1_221) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_454 P ec53021_2221_1_88 ec53021_2221_1_13 ec53021_2221_1_198 ec53021_2221_1_221 (ec53021_2221_1_630 P)

theorem ec53021_2221_1_643 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2221_1_449 P) ec53021_2221_1_16 ec53021_2221_1_208 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2221_1_449 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_2221_1_33 P) ec53021_2221_1_16) (Nat.add ec53021_2221_1_193 ec53021_2221_1_208) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_462 P (ec53021_2221_1_33 P) ec53021_2221_1_16 ec53021_2221_1_193 ec53021_2221_1_208 (ec53021_2221_1_636 P)

theorem ec53021_2221_1_644 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2221_1_449 P) (ec53021_2221_1_18 P) ec53021_2221_1_282 → @LE.le.{0} Real Real.instLE (ec53021_2221_1_33 P) (ec53021_2221_1_18 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_449 P) (Nat.add ec53021_2221_1_192 ec53021_2221_1_282) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_461 P (ec53021_2221_1_33 P) (ec53021_2221_1_18 P) ec53021_2221_1_192 ec53021_2221_1_282 (ec53021_2221_1_634 P)

theorem ec53021_2221_1_645 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2221_1_449 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec53021_2221_1_15) ec53021_2221_1_231 → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec53021_2221_1_88) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec53021_2221_1_15) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_449 P) (Nat.add ec53021_2221_1_211 ec53021_2221_1_231) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_461 P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec53021_2221_1_88) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec53021_2221_1_15) ec53021_2221_1_211 ec53021_2221_1_231 (ec53021_2221_1_637 P)

theorem ec53021_2221_1_646 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_411 P) (Nat.add ec53021_2221_1_298 ec53021_2221_1_336) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_536 P (ec53021_2221_1_582 P)

theorem ec53021_2221_1_649 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_411 P) ec53021_2221_1_388 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_411 P) (Nat.add ec53021_2221_1_378 ec53021_2221_1_388) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_418 P ec53021_2221_1_378 ec53021_2221_1_388 Bool.false Bool.false (ec53021_2221_1_646 P)

theorem ec53021_2221_1_650 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2221_1_449 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec53021_2221_1_30) (Nat.mul (nat_lit 1048576) ec53021_2221_1_171) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_457 P ec53021_2221_1_30 ec53021_2221_1_171 (nat_lit 1048576) (ec53021_2221_1_648 P)

theorem ec53021_2221_1_651 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2221_1_449 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec53021_2221_1_30)) (Nat.mul (nat_lit 69) ec53021_2221_1_172) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_455 P ec53021_2221_1_30 ec53021_2221_1_172 (nat_lit 69) (ec53021_2221_1_647 P)

theorem ec53021_2221_1_652 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53021_2221_1_30 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_449 P) (Nat.add (nat_lit 0) ec53021_2221_1_171) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_460 P OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53021_2221_1_30 (nat_lit 0) ec53021_2221_1_171 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec53021_2221_1_449 P)) (ec53021_2221_1_648 P)

theorem ec53021_2221_1_653 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_449 P) (Nat.add (nat_lit 0) ec53021_2221_1_171) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_652 P OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

theorem ec53021_2221_1_654 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2221_1_449 P) ec53021_2221_1_97 ec53021_2221_1_214 → @LT.lt.{0} Real Real.instLT ec53021_2221_1_42 ec53021_2221_1_97 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_449 P) (Nat.add ec53021_2221_1_179 ec53021_2221_1_214) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_460 P ec53021_2221_1_42 ec53021_2221_1_97 ec53021_2221_1_179 ec53021_2221_1_214 (ec53021_2221_1_651 P)

theorem ec53021_2221_1_655 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real ec53021_2221_1_12 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec53021_2221_1_15) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_449 P) (Nat.add ec53021_2221_1_232 ec53021_2221_1_277) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_628 P (ec53021_2221_1_448 P ec53021_2221_1_147 ec53021_2221_1_12 (ec53021_2221_1_438 P) (ec53021_2221_1_476 P))

theorem ec53021_2221_1_656 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_449 P) (Nat.add ec53021_2221_1_232 ec53021_2221_1_277) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_655 P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.false (nat_lit 15625) (nat_lit 6) (nat_lit 5) (@Eq.refl.{1} Bool Bool.true))

theorem ec53021_2221_1_657 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_449 P) (Nat.mul (Nat.succ (nat_lit 2127052736511)) ec53021_2221_1_185) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_459 P ec53021_2221_1_185 Bool.true (nat_lit 2127052736511) (ec53021_2221_1_653 P)

theorem ec53021_2221_1_658 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_411 P) (Nat.add ec53021_2221_1_341 ec53021_2221_1_360) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_594 P (ec53021_2221_1_550 P)

theorem ec53021_2221_1_659 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2221_1_449 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec53021_2221_1_29 ec53021_2221_1_12)) (Nat.add ec53021_2221_1_224 ec53021_2221_1_279) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_632 P (ec53021_2221_1_450 P ec53021_2221_1_147 ec53021_2221_1_12 (ec53021_2221_1_438 P) (ec53021_2221_1_476 P))

theorem ec53021_2221_1_660 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_449 P) (Nat.mul (Nat.succ (nat_lit 155910143999)) ec53021_2221_1_353) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_459 P ec53021_2221_1_353 Bool.false (nat_lit 155910143999) (ec53021_2221_1_656 P)

theorem ec53021_2221_1_661 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (ec53021_2221_1_33 P) (ec53021_2221_1_18 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_449 P) (Nat.add ec53021_2221_1_192 ec53021_2221_1_282) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_644 P (ec53021_2221_1_448 P ec53021_2221_1_156 (ec53021_2221_1_18 P) (ec53021_2221_1_439 P) (ec53021_2221_1_470 P))

theorem ec53021_2221_1_662 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2221_1_449 P) ec53021_2221_1_14 ec53021_2221_1_273 → @Eq.{1} Real ec53021_2221_1_14 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec53021_2221_1_29 ec53021_2221_1_12) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_449 P) (Nat.add ec53021_2221_1_350 ec53021_2221_1_273) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_454 P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec53021_2221_1_29 ec53021_2221_1_12) ec53021_2221_1_14 ec53021_2221_1_350 ec53021_2221_1_273 (ec53021_2221_1_659 P)

theorem ec53021_2221_1_663 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_449 P) (Nat.add ec53021_2221_1_192 ec53021_2221_1_282) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_661 P (ec53021_2221_1_444 P)

theorem ec53021_2221_1_664 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_411 P) (Nat.add ec53021_2221_1_376 ec53021_2221_1_367) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_561 P (ec53021_2221_1_593 P)

theorem ec53021_2221_1_665 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec53021_2221_1_297 P) (ec53021_2221_1_294 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_449 P) (Nat.add ec53021_2221_1_252 ec53021_2221_1_255) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_589 P (ec53021_2221_1_568 P)

theorem ec53021_2221_1_666 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_449 P) (Nat.add ec53021_2221_1_252 ec53021_2221_1_255) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_665 P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec53021_2221_1_288 P)).2

theorem ec53021_2221_1_667 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_449 P) (Nat.mul (Nat.succ (nat_lit 156709683199)) ec53021_2221_1_343) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_459 P ec53021_2221_1_343 Bool.false (nat_lit 156709683199) (ec53021_2221_1_663 P)

theorem ec53021_2221_1_668 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec53021_2221_1_89 P) (ec53021_2221_1_36 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_449 P) (Nat.add ec53021_2221_1_293 ec53021_2221_1_183) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_454 P (ec53021_2221_1_36 P) (ec53021_2221_1_89 P) ec53021_2221_1_293 ec53021_2221_1_183 (ec53021_2221_1_455 P (ec53021_2221_1_18 P) ec53021_2221_1_281 (nat_lit 196) (ec53021_2221_1_450 P ec53021_2221_1_156 (ec53021_2221_1_18 P) (ec53021_2221_1_439 P) (ec53021_2221_1_470 P))) (ec53021_2221_1_640 P)

theorem ec53021_2221_1_669 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_449 P) (Nat.add ec53021_2221_1_293 ec53021_2221_1_183) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_668 P (ec53021_2221_1_69 P)

theorem ec53021_2221_1_670 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 31588559104348) ec53021_2221_1_164 (Nat.add (Nat.add ec53021_2221_1_446 ec53021_2221_1_465) (Nat.mul (Nat.succ n) (Nat.add (ec53021_2221_1_169 ec53021_2221_1_102) (Nat.mul (nat_lit 512) ec53021_2221_1_259))))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 31588559104348) ec53021_2221_1_164 (ec53021_2221_1_442 P)) (Nat.add ec53021_2221_1_446 ec53021_2221_1_465) s → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 512) (ec53021_2221_1_230 P)) (ec53021_2221_1_187 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_586 P (ec53021_2221_1_578 P)

theorem ec53021_2221_1_671 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 31588559104348) ec53021_2221_1_164 (Nat.add (Nat.add ec53021_2221_1_446 ec53021_2221_1_465) (Nat.mul (Nat.succ (nat_lit 24)) (Nat.add (ec53021_2221_1_169 ec53021_2221_1_102) (Nat.mul (nat_lit 512) ec53021_2221_1_259))))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 31588559104348) ec53021_2221_1_164 (ec53021_2221_1_442 P)) (Nat.add ec53021_2221_1_446 ec53021_2221_1_465) s → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 512) (ec53021_2221_1_230 P)) (ec53021_2221_1_187 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_670 P (nat_lit 24)

theorem ec53021_2221_1_672 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 31588559104348) ec53021_2221_1_164 (ec53021_2221_1_442 P)) (Nat.add ec53021_2221_1_446 ec53021_2221_1_465) s → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 512) (ec53021_2221_1_230 P)) (ec53021_2221_1_187 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_671 P (@Eq.refl.{1} Bool Bool.true)

theorem ec53021_2221_1_673 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 31588559104348) ec53021_2221_1_164 (ec53021_2221_1_442 P)) (Nat.add ec53021_2221_1_446 ec53021_2221_1_465) Bool.true → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 512) (ec53021_2221_1_230 P)) (ec53021_2221_1_187 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_672 P Bool.true

theorem ec53021_2221_1_674 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec53021_2221_1_284 P) (ec53021_2221_1_235 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_449 P) (Nat.add ec53021_2221_1_261 ec53021_2221_1_248) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_574 P (ec53021_2221_1_591 P)

theorem ec53021_2221_1_675 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_449 P) (Nat.mul (Nat.succ (nat_lit 24)) ec53021_2221_1_348) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_459 P ec53021_2221_1_348 Bool.false (nat_lit 24) (ec53021_2221_1_666 P)

theorem ec53021_2221_1_676 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_449 P) (Nat.mul (Nat.succ (nat_lit 799539199)) ec53021_2221_1_344) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_459 P ec53021_2221_1_344 Bool.false (nat_lit 799539199) (ec53021_2221_1_669 P)

theorem ec53021_2221_1_677 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_449 P) (Nat.add ec53021_2221_1_261 ec53021_2221_1_248) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_674 P (ec53021_2221_1_133 P (ec53021_2221_1_167 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec53021_2221_1_83 P)) (ec53021_2221_1_284 P) (ec53021_2221_1_235 P) (ec53021_2221_1_285 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.scale (ec53021_2221_1_129 P) (nat_lit 1000) (ec53021_2221_1_83 P) (ec53021_2221_1_230 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec53021_2221_1_230 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec53021_2221_1_167 P) (ec53021_2221_1_83 P) Bool.false (nat_lit 1000) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec53021_2221_1_79 (ec53021_2221_1_83 P) Bool.false (nat_lit 1000) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 1000)))))

theorem ec53021_2221_1_678 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec53021_2221_1_294 P) (ec53021_2221_1_286 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_449 P) (Nat.add ec53021_2221_1_256 ec53021_2221_1_249) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_576 P (ec53021_2221_1_590 P)

theorem ec53021_2221_1_679 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_411 P) (Nat.add ec53021_2221_1_287 ec53021_2221_1_366) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_551 P (ec53021_2221_1_611 P)

theorem ec53021_2221_1_680 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_411 P) ec53021_2221_1_404 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_411 P) (Nat.add ec53021_2221_1_383 ec53021_2221_1_404) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_418 P ec53021_2221_1_383 ec53021_2221_1_404 Bool.false Bool.false (ec53021_2221_1_679 P)

theorem ec53021_2221_1_681 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_449 P) ec53021_2221_1_320 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_449 P) (Nat.add ec53021_2221_1_346 ec53021_2221_1_320) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_452 P ec53021_2221_1_346 ec53021_2221_1_320 Bool.false Bool.false (ec53021_2221_1_676 P)

theorem ec53021_2221_1_682 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_449 P) (Nat.mul (Nat.succ (nat_lit 24)) ec53021_2221_1_351) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_459 P ec53021_2221_1_351 Bool.false (nat_lit 24) (ec53021_2221_1_677 P)

theorem ec53021_2221_1_683 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_449 P) (Nat.add ec53021_2221_1_256 ec53021_2221_1_249) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_678 P (ec53021_2221_1_133 P (ec53021_2221_1_181 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53021_2221_1_167 P)) (ec53021_2221_1_294 P) (ec53021_2221_1_286 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec53021_2221_1_152 P (ec53021_2221_1_181 P)) (ec53021_2221_1_294 P) (ec53021_2221_1_305 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec53021_2221_1_129 P) (ec53021_2221_1_181 P) (ec53021_2221_1_174 P) (ec53021_2221_1_234 P) (ec53021_2221_1_305 P) (ec53021_2221_1_135 P) (ec53021_2221_1_188 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec53021_2221_1_181 P) (ec53021_2221_1_174 P) ec53021_2221_1_30 (ec53021_2221_1_174 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec53021_2221_1_174 P)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec53021_2221_1_181 P) (ec53021_2221_1_129 P) (ec53021_2221_1_234 P) (ec53021_2221_1_174 P) (ec53021_2221_1_305 P) (ec53021_2221_1_188 P) (ec53021_2221_1_135 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec53021_2221_1_181 P) ec53021_2221_1_30 (ec53021_2221_1_174 P) (ec53021_2221_1_174 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec53021_2221_1_174 P))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.neg (ec53021_2221_1_129 P) (ec53021_2221_1_167 P) (ec53021_2221_1_284 P) (ec53021_2221_1_285 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.neg_rule (ec53021_2221_1_167 P)))

theorem ec53021_2221_1_684 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_449 P) (Nat.mul (Nat.succ (nat_lit 24)) ec53021_2221_1_345) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_459 P ec53021_2221_1_345 Bool.false (nat_lit 24) (ec53021_2221_1_683 P)

theorem ec53021_2221_1_685 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2221_1_449 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_2221_1_138 P) (ec53021_2221_1_89 P))) (Nat.add ec53021_2221_1_269 ec53021_2221_1_186) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_524 P (ec53021_2221_1_642 P)

theorem ec53021_2221_1_686 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE ec53021_2221_1_107 (ec53021_2221_1_33 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_449 P) (Nat.add ec53021_2221_1_265 ec53021_2221_1_193) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_538 P (ec53021_2221_1_636 P)

theorem ec53021_2221_1_687 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec53021_2221_1_236 P) (ec53021_2221_1_187 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_449 P) (Nat.add ec53021_2221_1_237 ec53021_2221_1_253) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_610 P (ec53021_2221_1_580 P)

theorem ec53021_2221_1_688 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_449 P) (Nat.add ec53021_2221_1_237 ec53021_2221_1_253) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_687 P (ec53021_2221_1_85 P (ec53021_2221_1_139 P) (ec53021_2221_1_95 P) (ec53021_2221_1_236 P) (ec53021_2221_1_187 P) (ec53021_2221_1_242 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec53021_2221_1_187 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec53021_2221_1_139 P) (ec53021_2221_1_95 P) Bool.false (nat_lit 1) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec53021_2221_1_30 (ec53021_2221_1_95 P) Bool.false (nat_lit 1) (nat_lit 1) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.one)))

theorem ec53021_2221_1_689 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2221_1_449 P) (ec53021_2221_1_240 P) ec53021_2221_1_263 → @Eq.{1} Real (ec53021_2221_1_240 P) (ec53021_2221_1_228 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_449 P) (Nat.add ec53021_2221_1_329 ec53021_2221_1_263) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_454 P (ec53021_2221_1_228 P) (ec53021_2221_1_240 P) ec53021_2221_1_329 ec53021_2221_1_263 (ec53021_2221_1_685 P)

theorem ec53021_2221_1_690 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_449 P) (Nat.add ec53021_2221_1_265 ec53021_2221_1_193) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_686 P (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec53021_2221_1_103 (ec53021_2221_1_19 P) (ec53021_2221_1_108 P) ec53021_2221_1_441)

theorem ec53021_2221_1_691 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_449 P) (Nat.mul (Nat.succ (nat_lit 24)) ec53021_2221_1_339) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_459 P ec53021_2221_1_339 Bool.false (nat_lit 24) (ec53021_2221_1_688 P)

theorem ec53021_2221_1_692 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_449 P) (Nat.mul (Nat.succ (nat_lit 155910143999)) ec53021_2221_1_328) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_459 P ec53021_2221_1_328 Bool.false (nat_lit 155910143999) (ec53021_2221_1_690 P)

theorem ec53021_2221_1_693 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real ec53021_2221_1_14 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec53021_2221_1_29 ec53021_2221_1_12) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_449 P) (Nat.add ec53021_2221_1_350 ec53021_2221_1_273) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_662 P (ec53021_2221_1_502 P)

theorem ec53021_2221_1_694 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_449 P) (Nat.add ec53021_2221_1_350 ec53021_2221_1_273) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_693 P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 1000000) (nat_lit 6) (nat_lit 2) (nat_lit 15625) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true))

theorem ec53021_2221_1_695 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_449 P) ec53021_2221_1_354 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_449 P) (Nat.add ec53021_2221_1_342 ec53021_2221_1_354) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_452 P ec53021_2221_1_342 ec53021_2221_1_354 Bool.false Bool.false (ec53021_2221_1_691 P)

theorem ec53021_2221_1_696 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (ec53021_2221_1_250 P) (ec53021_2221_1_297 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_449 P) (Nat.add ec53021_2221_1_229 ec53021_2221_1_251) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_616 P (ec53021_2221_1_585 P)

theorem ec53021_2221_1_697 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_449 P) ec53021_2221_1_384 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_449 P) (Nat.add ec53021_2221_1_337 ec53021_2221_1_384) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_452 P ec53021_2221_1_337 ec53021_2221_1_384 Bool.false Bool.true (ec53021_2221_1_692 P)

theorem ec53021_2221_1_698 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_449 P) (Nat.mul (Nat.succ (nat_lit 155910143999)) ec53021_2221_1_379) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_459 P ec53021_2221_1_379 Bool.false (nat_lit 155910143999) (ec53021_2221_1_694 P)

theorem ec53021_2221_1_699 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_449 P) ec53021_2221_1_357 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_449 P) (Nat.add ec53021_2221_1_380 ec53021_2221_1_357) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_452 P ec53021_2221_1_380 ec53021_2221_1_357 Bool.false Bool.false (ec53021_2221_1_698 P)

theorem ec53021_2221_1_700 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec53021_2221_1_243 P) (ec53021_2221_1_241 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_449 P) (Nat.add ec53021_2221_1_239 ec53021_2221_1_244) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_615 P (ec53021_2221_1_598 P)

theorem ec53021_2221_1_701 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec53021_2221_1_250 P) (ec53021_2221_1_243 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_449 P) (Nat.add ec53021_2221_1_245 ec53021_2221_1_233) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_601 P (ec53021_2221_1_607 P)

theorem ec53021_2221_1_702 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_449 P) (Nat.add ec53021_2221_1_245 ec53021_2221_1_233) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_701 P (ec53021_2221_1_247 P).2

theorem ec53021_2221_1_703 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_449 P) (Nat.add ec53021_2221_1_239 ec53021_2221_1_244) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_700 P (ec53021_2221_1_85 P (ec53021_2221_1_144 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53021_2221_1_139 P)) (ec53021_2221_1_243 P) (ec53021_2221_1_241 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec53021_2221_1_105 P (ec53021_2221_1_144 P)) (ec53021_2221_1_243 P) (ec53021_2221_1_264 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec53021_2221_1_82 P) (ec53021_2221_1_144 P) (ec53021_2221_1_119 P) (ec53021_2221_1_189 P) (ec53021_2221_1_264 P) (ec53021_2221_1_86 P) (ec53021_2221_1_150 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec53021_2221_1_144 P) (ec53021_2221_1_119 P) ec53021_2221_1_30 (ec53021_2221_1_119 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec53021_2221_1_119 P)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec53021_2221_1_144 P) (ec53021_2221_1_82 P) (ec53021_2221_1_189 P) (ec53021_2221_1_119 P) (ec53021_2221_1_264 P) (ec53021_2221_1_150 P) (ec53021_2221_1_86 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec53021_2221_1_144 P) ec53021_2221_1_30 (ec53021_2221_1_119 P) (ec53021_2221_1_119 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec53021_2221_1_119 P))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.neg (ec53021_2221_1_82 P) (ec53021_2221_1_139 P) (ec53021_2221_1_236 P) (ec53021_2221_1_242 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.neg_rule (ec53021_2221_1_131 P)))

theorem ec53021_2221_1_704 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_449 P) (Nat.mul (Nat.succ (nat_lit 24)) ec53021_2221_1_323) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_459 P ec53021_2221_1_323 Bool.false (nat_lit 24) (ec53021_2221_1_702 P)

theorem ec53021_2221_1_705 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2221_1_449 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_2221_1_230 P) ec53021_2221_1_44) (Nat.add ec53021_2221_1_259 ec53021_2221_1_182) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_564 P (ec53021_2221_1_650 P)

theorem ec53021_2221_1_706 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_449 P) (Nat.mul (Nat.succ (nat_lit 24)) ec53021_2221_1_324) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_459 P ec53021_2221_1_324 Bool.false (nat_lit 24) (ec53021_2221_1_703 P)

theorem ec53021_2221_1_707 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_449 P) ec53021_2221_1_352 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_449 P) (Nat.add ec53021_2221_1_325 ec53021_2221_1_352) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_452 P ec53021_2221_1_325 ec53021_2221_1_352 Bool.false Bool.false (ec53021_2221_1_704 P)

theorem ec53021_2221_1_708 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_449 P) ec53021_2221_1_349 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_449 P) (Nat.add ec53021_2221_1_330 ec53021_2221_1_349) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_452 P ec53021_2221_1_330 ec53021_2221_1_349 Bool.false Bool.false (ec53021_2221_1_706 P)

theorem ec53021_2221_1_709 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real ec53021_2221_1_16 ec53021_2221_1_29 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_449 P) (Nat.add ec53021_2221_1_209 ec53021_2221_1_225) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_633 P (ec53021_2221_1_623 P)

theorem ec53021_2221_1_710 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_449 P) (Nat.add ec53021_2221_1_209 ec53021_2221_1_225) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_709 P ec53021_2221_1_43

theorem ec53021_2221_1_711 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real ec53021_2221_1_13 ec53021_2221_1_88 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_449 P) (Nat.add ec53021_2221_1_198 ec53021_2221_1_221) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_639 P (ec53021_2221_1_621 P)

theorem ec53021_2221_1_712 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_449 P) (Nat.add ec53021_2221_1_198 ec53021_2221_1_221) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_711 P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false)

theorem ec53021_2221_1_713 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec53021_2221_1_240 P) (ec53021_2221_1_228 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_449 P) (Nat.add ec53021_2221_1_329 ec53021_2221_1_263) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_689 P (ec53021_2221_1_545 P)

theorem ec53021_2221_1_714 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec53021_2221_1_88) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec53021_2221_1_15) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_449 P) (Nat.add ec53021_2221_1_211 ec53021_2221_1_231) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_645 P (ec53021_2221_1_618 P)

theorem ec53021_2221_1_715 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_449 P) (Nat.add ec53021_2221_1_211 ec53021_2221_1_231) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_714 P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)).1

theorem ec53021_2221_1_716 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_449 P) (Nat.mul (Nat.succ (nat_lit 799539199)) ec53021_2221_1_318) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_459 P ec53021_2221_1_318 Bool.false (nat_lit 799539199) (ec53021_2221_1_710 P)

theorem ec53021_2221_1_717 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_449 P) (Nat.mul (Nat.succ (nat_lit 930663628799)) ec53021_2221_1_314) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_459 P ec53021_2221_1_314 Bool.false (nat_lit 930663628799) (ec53021_2221_1_712 P)

theorem ec53021_2221_1_718 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2221_1_449 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_2221_1_33 P) ec53021_2221_1_16) (Nat.add ec53021_2221_1_193 ec53021_2221_1_208) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_643 P (ec53021_2221_1_625 P)

theorem ec53021_2221_1_719 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_449 P) (Nat.mul (Nat.succ (nat_lit 3654143999)) ec53021_2221_1_319) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_459 P ec53021_2221_1_319 Bool.false (nat_lit 3654143999) (ec53021_2221_1_715 P)

theorem ec53021_2221_1_720 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_449 P) ec53021_2221_1_385 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_449 P) (Nat.add ec53021_2221_1_317 ec53021_2221_1_385) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_452 P ec53021_2221_1_317 ec53021_2221_1_385 Bool.false Bool.false (ec53021_2221_1_717 P)

theorem ec53021_2221_1_721 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_449 P) ec53021_2221_1_195 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_449 P) (Nat.add ec53021_2221_1_321 ec53021_2221_1_195) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_452 P ec53021_2221_1_321 ec53021_2221_1_195 Bool.false Bool.true (ec53021_2221_1_719 P)

theorem ec53021_2221_1_722 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_449 P) (Nat.add ec53021_2221_1_329 ec53021_2221_1_263) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_713 P (ec53021_2221_1_472 P)

theorem ec53021_2221_1_723 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_449 P) (Nat.mul (Nat.succ (nat_lit 799539199)) ec53021_2221_1_372) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_459 P ec53021_2221_1_372 Bool.false (nat_lit 799539199) (ec53021_2221_1_722 P)

theorem ec53021_2221_1_724 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_449 P) ec53021_2221_1_371 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_449 P) (Nat.add ec53021_2221_1_374 ec53021_2221_1_371) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_452 P ec53021_2221_1_374 ec53021_2221_1_371 Bool.false Bool.true (ec53021_2221_1_723 P)

theorem ec53021_2221_1_725 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec53021_2221_1_120 P) (ec53021_2221_1_63 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_449 P) (Nat.add ec53021_2221_1_291 ec53021_2221_1_308) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_458 P (ec53021_2221_1_120 P) (ec53021_2221_1_63 P) ec53021_2221_1_291 ec53021_2221_1_308 (ec53021_2221_1_450 P ec53021_2221_1_158 (ec53021_2221_1_120 P) (ec53021_2221_1_440 P) (ec53021_2221_1_447 P)) (ec53021_2221_1_718 P)

theorem ec53021_2221_1_726 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_449 P) (Nat.add ec53021_2221_1_291 ec53021_2221_1_308) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_725 P (ec53021_2221_1_463 P)

theorem ec53021_2221_1_727 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec53021_2221_1_42 ec53021_2221_1_97 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_449 P) (Nat.add ec53021_2221_1_179 ec53021_2221_1_214) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_654 P (ec53021_2221_1_638 P)

theorem ec53021_2221_1_728 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_449 P) (Nat.add ec53021_2221_1_179 ec53021_2221_1_214) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_727 P OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1

theorem ec53021_2221_1_729 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_449 P) (Nat.mul (Nat.succ (nat_lit 31012251647)) ec53021_2221_1_307) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_459 P ec53021_2221_1_307 Bool.true (nat_lit 31012251647) (ec53021_2221_1_728 P)

theorem ec53021_2221_1_730 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_449 P) (Nat.mul (Nat.succ (nat_lit 799539199)) ec53021_2221_1_368) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_459 P ec53021_2221_1_368 Bool.false (nat_lit 799539199) (ec53021_2221_1_726 P)

theorem ec53021_2221_1_731 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec53021_2221_1_240 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_2221_1_230 P) ec53021_2221_1_44) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_449 P) (Nat.add ec53021_2221_1_266 ec53021_2221_1_322) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_560 P (ec53021_2221_1_705 P)

theorem ec53021_2221_1_732 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_449 P) ec53021_2221_1_386 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_449 P) (Nat.add ec53021_2221_1_311 ec53021_2221_1_386) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_452 P ec53021_2221_1_311 ec53021_2221_1_386 Bool.true Bool.false (ec53021_2221_1_729 P)

theorem ec53021_2221_1_733 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_449 P) (Nat.add ec53021_2221_1_266 ec53021_2221_1_322) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_731 P ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec53021_2221_1_230 P)).2.1 ((ec53021_2221_1_223 P).1 ((ec53021_2221_1_127 P).2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 260) ec53021_2221_1_20 (ec53021_2221_1_166 P) ec53021_2221_1_118 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53021_2221_1_114 P) (nat_lit 0) ec53021_2221_1_46 (ec53021_2221_1_206 P) (ec53021_2221_1_356 P) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (ec53021_2221_1_280 P Bool.false Bool.false (ec53021_2221_1_238 P Bool.false (nat_lit 63) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec53021_2221_1_199 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53021_2221_1_19 P) (nat_lit 0) ec53021_2221_1_40 (ec53021_2221_1_207 P) (ec53021_2221_1_373 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)).1)) (ec53021_2221_1_423 P)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules (ec53021_2221_1_4 P) ec53021_2221_1_23 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 98))).1))

theorem ec53021_2221_1_734 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_449 P) ec53021_2221_1_399 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_449 P) (Nat.add ec53021_2221_1_369 ec53021_2221_1_399) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_452 P ec53021_2221_1_369 ec53021_2221_1_399 Bool.false Bool.true (ec53021_2221_1_730 P)

theorem ec53021_2221_1_735 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_449 P) (Nat.mul (Nat.succ (nat_lit 12199)) ec53021_2221_1_370) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_459 P ec53021_2221_1_370 Bool.true (nat_lit 12199) (ec53021_2221_1_733 P)

theorem ec53021_2221_1_736 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_411 P) (Nat.add ec53021_2221_1_378 ec53021_2221_1_388) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_649 P (ec53021_2221_1_658 P)

theorem ec53021_2221_1_737 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_449 P) (Nat.add ec53021_2221_1_380 ec53021_2221_1_357) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_699 P (ec53021_2221_1_660 P)

theorem ec53021_2221_1_738 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_449 P) (Nat.add ec53021_2221_1_342 ec53021_2221_1_354) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_695 P (ec53021_2221_1_682 P)

theorem ec53021_2221_1_739 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_449 P) ec53021_2221_1_406 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_449 P) (Nat.add ec53021_2221_1_387 ec53021_2221_1_406) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_452 P ec53021_2221_1_387 ec53021_2221_1_406 Bool.false Bool.false (ec53021_2221_1_738 P)

theorem ec53021_2221_1_740 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_449 P) (Nat.add ec53021_2221_1_325 ec53021_2221_1_352) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_707 P (ec53021_2221_1_675 P)

theorem ec53021_2221_1_742 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_449 P) (Nat.add ec53021_2221_1_321 ec53021_2221_1_195) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_721 P (ec53021_2221_1_657 P)

theorem ec53021_2221_1_743 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_449 P) ec53021_2221_1_394 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_449 P) (Nat.add ec53021_2221_1_364 ec53021_2221_1_394) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_452 P ec53021_2221_1_364 ec53021_2221_1_394 Bool.true Bool.true (ec53021_2221_1_742 P)

theorem ec53021_2221_1_744 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_449 P) (Nat.add ec53021_2221_1_346 ec53021_2221_1_320) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_681 P (ec53021_2221_1_716 P)

theorem ec53021_2221_1_745 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_449 P) (Nat.add ec53021_2221_1_362 ec53021_2221_1_392) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_605 P (ec53021_2221_1_737 P)

theorem ec53021_2221_1_746 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_411 P) (Nat.add ec53021_2221_1_383 ec53021_2221_1_404) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_680 P (ec53021_2221_1_736 P)

theorem ec53021_2221_1_747 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_449 P) (Nat.add ec53021_2221_1_365 ec53021_2221_1_382) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_575 P (ec53021_2221_1_744 P)

theorem ec53021_2221_1_748 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_449 P) ec53021_2221_1_395 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_449 P) (Nat.add ec53021_2221_1_401 ec53021_2221_1_395) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_452 P ec53021_2221_1_401 ec53021_2221_1_395 Bool.false Bool.false (ec53021_2221_1_747 P)

theorem ec53021_2221_1_749 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_449 P) (Nat.add ec53021_2221_1_374 ec53021_2221_1_371) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_724 P (ec53021_2221_1_735 P)

theorem ec53021_2221_1_751 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_449 P) (Nat.add ec53021_2221_1_311 ec53021_2221_1_386) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_732 P (ec53021_2221_1_740 P)

theorem ec53021_2221_1_752 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_449 P) (Nat.add ec53021_2221_1_387 ec53021_2221_1_406) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_739 P (ec53021_2221_1_745 P)

theorem ec53021_2221_1_753 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_449 P) (Nat.add ec53021_2221_1_369 ec53021_2221_1_399) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_734 P (ec53021_2221_1_749 P)

theorem ec53021_2221_1_754 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_449 P) ec53021_2221_1_435 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_449 P) (Nat.add ec53021_2221_1_432 ec53021_2221_1_435) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_452 P ec53021_2221_1_432 ec53021_2221_1_435 Bool.false Bool.true (ec53021_2221_1_752 P)

theorem ec53021_2221_1_755 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_449 P) (Nat.add ec53021_2221_1_364 ec53021_2221_1_394) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_743 P (ec53021_2221_1_751 P)

theorem ec53021_2221_1_756 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_449 P) ec53021_2221_1_431 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_449 P) (Nat.add ec53021_2221_1_407 ec53021_2221_1_431) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_452 P ec53021_2221_1_407 ec53021_2221_1_431 Bool.true Bool.false (ec53021_2221_1_755 P)

variable {P} (r : Plan P)

namespace Plan

theorem ec53021_3397_1_3 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LE.le.{0} Real Real.instLE (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)) (@OfNat.ofNat.{0} Nat (nat_lit 300) (instOfNatNat (nat_lit 300)))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@LE.le.{0} Real Real.instLE (Real.exp (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@OfNat.ofNat.{0} Real (nat_lit 10000) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9999) (instOfNatNat (nat_lit 9999))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 9998) (instOfNatNat (nat_lit 9998))))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.scale_bounds P).2.2

theorem ec53021_3397_1_22 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)) (@OfNat.ofNat.{0} Nat (nat_lit 300) (instOfNatNat (nat_lit 300)))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec53021_3397_1_3 P).1

theorem ec53021_3397_1_23 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (Real.exp (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@OfNat.ofNat.{0} Real (nat_lit 10000) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9999) (instOfNatNat (nat_lit 9999))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 9998) (instOfNatNat (nat_lit 9998))))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec53021_3397_1_3 P).2

theorem ec53021_3397_1_29 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 220) (@instOfNatAtLeastTwo.{0} Real (nat_lit 220) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 219) (instOfNatNat (nat_lit 219))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 218) (instOfNatNat (nat_lit 218)))))))) (@Nat.cast.{0} Real Real.instNatCast (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup.q P C))) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup.rate P C i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup.rate_lo P C i

theorem ec53021_3397_1_150 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_3397_1_63 P C) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_3397_1_0 P r) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3397_1_63 P C) (ec53021_3397_1_0 P r))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_3397_1_63 P C) → @LT.lt.{0} Real Real.instLT (ec53021_3397_1_0 P r) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3397_1_63 P C) (ec53021_3397_1_0 P r)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec53021_3397_1_63 P C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_3397_1_0 P r) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3397_1_63 P C) (ec53021_3397_1_0 P r)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec53021_3397_1_63 P C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (ec53021_3397_1_0 P r) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3397_1_63 P C) (ec53021_3397_1_0 P r))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_3397_1_63 P C) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_3397_1_0 P r) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3397_1_63 P C) (ec53021_3397_1_0 P r))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_3397_1_63 P C) → @LE.le.{0} Real Real.instLE (ec53021_3397_1_0 P r) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3397_1_63 P C) (ec53021_3397_1_0 P r)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec53021_3397_1_63 P C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_3397_1_0 P r) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3397_1_63 P C) (ec53021_3397_1_0 P r)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec53021_3397_1_63 P C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec53021_3397_1_0 P r) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3397_1_63 P C) (ec53021_3397_1_0 P r))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_3397_1_63 P C) → @LE.le.{0} Real Real.instLE (ec53021_3397_1_63 P C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3397_1_63 P C) (ec53021_3397_1_0 P r)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_3397_1_0 P r) → @LE.le.{0} Real Real.instLE (ec53021_3397_1_0 P r) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3397_1_63 P C) (ec53021_3397_1_0 P r)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3397_1_63 P C) (ec53021_3397_1_0 P r)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3397_1_63 P C) (ec53021_3397_1_0 P r))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53021_3397_1_63 P C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53021_3397_1_0 P r)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3397_1_63 P C) (ec53021_3397_1_0 P r)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3397_1_63 P C) (ec53021_3397_1_0 P r))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53021_3397_1_63 P C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53021_3397_1_0 P r)))))))))))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec53021_3397_1_63 P C) (ec53021_3397_1_0 P r)

@[reducible] noncomputable def ec53021_3397_1_281 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3397_1_276

@[reducible] noncomputable def ec53021_3397_1_282 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3397_1_276

@[reducible] noncomputable def ec53021_3397_1_283 :
    Nat :=
  ec53021_3397_1_281 (nat_lit 1)

@[reducible] noncomputable def ec53021_3397_1_290 :
    Nat :=
  ec53021_3397_1_282 (nat_lit 1)

theorem ec53021_3397_1_300 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec53021_3397_1_298 P))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec53021_3397_1_298 P))) (ec53021_3397_1_298 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec53021_3397_1_298 P)

@[reducible] noncomputable def ec53021_3397_1_301 :
    Nat :=
  Nat.add (nat_lit 0) ec53021_3397_1_283

@[reducible] noncomputable def ec53021_3397_1_302 :
    Nat :=
  Nat.mul (nat_lit 69) ec53021_3397_1_290

@[reducible] noncomputable def ec53021_3397_1_305 :
    Nat :=
  ec53021_3397_1_281 ec53021_3397_1_5

@[reducible] noncomputable def ec53021_3397_1_306 :
    Nat :=
  ec53021_3397_1_282 ec53021_3397_1_5

theorem ec53021_3397_1_308 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec53021_3397_1_298 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec53021_3397_1_300 P).1

@[reducible] noncomputable def ec53021_3397_1_321 :
    Nat :=
  ec53021_3397_1_282 ec53021_3397_1_35

@[reducible] noncomputable def ec53021_3397_1_322 :
    Nat :=
  ec53021_3397_1_281 ec53021_3397_1_35

theorem ec53021_3397_1_323 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec53021_3397_1_319 P))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec53021_3397_1_319 P))) (ec53021_3397_1_319 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec53021_3397_1_319 P)

@[reducible] noncomputable def ec53021_3397_1_325 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1144226)) ec53021_3397_1_301

@[reducible] noncomputable def ec53021_3397_1_331 :
    Nat :=
  ec53021_3397_1_281 ec53021_3397_1_83

@[reducible] noncomputable def ec53021_3397_1_332 :
    Nat :=
  Nat.mul (nat_lit 6) ec53021_3397_1_321

@[reducible] noncomputable def ec53021_3397_1_333 :
    Nat :=
  ec53021_3397_1_282 ec53021_3397_1_83

@[reducible] noncomputable def ec53021_3397_1_338 :
    Nat :=
  ec53021_3397_1_281 ec53021_3397_1_111

@[reducible] noncomputable def ec53021_3397_1_339 :
    Nat :=
  ec53021_3397_1_282 ec53021_3397_1_111

theorem ec53021_3397_1_342 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_3397_1_327 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3397_1_327 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_3397_1_327 P) → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3397_1_327 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec53021_3397_1_327 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3397_1_327 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec53021_3397_1_327 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3397_1_327 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_3397_1_327 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3397_1_327 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_3397_1_327 P) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3397_1_327 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec53021_3397_1_327 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3397_1_327 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec53021_3397_1_327 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3397_1_327 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_3397_1_327 P) → @LE.le.{0} Real Real.instLE (ec53021_3397_1_327 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3397_1_327 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3397_1_327 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3397_1_327 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3397_1_327 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53021_3397_1_327 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3397_1_327 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3397_1_327 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53021_3397_1_327 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)))))))))))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec53021_3397_1_327 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)

@[reducible] noncomputable def ec53021_3397_1_345 :
    Nat :=
  ec53021_3397_1_281 ec53021_3397_1_158

@[reducible] noncomputable def ec53021_3397_1_346 :
    Nat :=
  Nat.mul (nat_lit 100) ec53021_3397_1_338

@[reducible] noncomputable def ec53021_3397_1_350 :
    Nat :=
  Nat.mul (nat_lit 594) ec53021_3397_1_339

@[reducible] noncomputable def ec53021_3397_1_351 :
    Nat :=
  Nat.mul (nat_lit 1) ec53021_3397_1_339

@[reducible] noncomputable def ec53021_3397_1_352 :
    Nat :=
  ec53021_3397_1_282 ec53021_3397_1_158

@[reducible] noncomputable def ec53021_3397_1_354 :
    Nat :=
  Nat.mul (nat_lit 196) ec53021_3397_1_345

@[reducible] noncomputable def ec53021_3397_1_355 :
    Nat :=
  ec53021_3397_1_281 ec53021_3397_1_186

@[reducible] noncomputable def ec53021_3397_1_357 :
    Nat :=
  ec53021_3397_1_282 ec53021_3397_1_186

@[reducible] noncomputable def ec53021_3397_1_358 :
    Nat :=
  Nat.mul (nat_lit 300) ec53021_3397_1_352

@[reducible] noncomputable def ec53021_3397_1_369 :
    Nat :=
  ec53021_3397_1_281 ec53021_3397_1_213

@[reducible] noncomputable def ec53021_3397_1_370 :
    Nat :=
  ec53021_3397_1_282 ec53021_3397_1_213

@[reducible] noncomputable def ec53021_3397_1_375 :
    Nat :=
  ec53021_3397_1_282 ec53021_3397_1_228

@[reducible] noncomputable def ec53021_3397_1_376 :
    Nat :=
  ec53021_3397_1_281 ec53021_3397_1_228

@[reducible] noncomputable def ec53021_3397_1_390 :
    Nat :=
  ec53021_3397_1_281 ec53021_3397_1_240

@[reducible] noncomputable def ec53021_3397_1_392 :
    Nat :=
  ec53021_3397_1_282 ec53021_3397_1_240

@[reducible] noncomputable def ec53021_3397_1_397 :
    Nat :=
  ec53021_3397_1_281 ec53021_3397_1_255

@[reducible] noncomputable def ec53021_3397_1_399 :
    Nat :=
  ec53021_3397_1_282 ec53021_3397_1_255

@[reducible] noncomputable def ec53021_3397_1_408 :
    Nat :=
  ec53021_3397_1_281 ec53021_3397_1_270

@[reducible] noncomputable def ec53021_3397_1_411 :
    Nat :=
  ec53021_3397_1_282 ec53021_3397_1_270

theorem ec53021_3397_1_412 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_3397_1_365 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_3397_1_63 P C) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3397_1_365 P) (ec53021_3397_1_63 P C))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_3397_1_365 P) → @LT.lt.{0} Real Real.instLT (ec53021_3397_1_63 P C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3397_1_365 P) (ec53021_3397_1_63 P C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec53021_3397_1_365 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_3397_1_63 P C) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3397_1_365 P) (ec53021_3397_1_63 P C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec53021_3397_1_365 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (ec53021_3397_1_63 P C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3397_1_365 P) (ec53021_3397_1_63 P C))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_3397_1_365 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_3397_1_63 P C) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3397_1_365 P) (ec53021_3397_1_63 P C))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_3397_1_365 P) → @LE.le.{0} Real Real.instLE (ec53021_3397_1_63 P C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3397_1_365 P) (ec53021_3397_1_63 P C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec53021_3397_1_365 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_3397_1_63 P C) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3397_1_365 P) (ec53021_3397_1_63 P C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec53021_3397_1_365 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec53021_3397_1_63 P C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3397_1_365 P) (ec53021_3397_1_63 P C))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_3397_1_365 P) → @LE.le.{0} Real Real.instLE (ec53021_3397_1_365 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3397_1_365 P) (ec53021_3397_1_63 P C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_3397_1_63 P C) → @LE.le.{0} Real Real.instLE (ec53021_3397_1_63 P C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3397_1_365 P) (ec53021_3397_1_63 P C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3397_1_365 P) (ec53021_3397_1_63 P C)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3397_1_365 P) (ec53021_3397_1_63 P C))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53021_3397_1_365 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53021_3397_1_63 P C)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3397_1_365 P) (ec53021_3397_1_63 P C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3397_1_365 P) (ec53021_3397_1_63 P C))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53021_3397_1_365 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53021_3397_1_63 P C)))))))))))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec53021_3397_1_365 P) (ec53021_3397_1_63 P C)

@[reducible] noncomputable def ec53021_3397_1_417 :
    Nat :=
  Nat.mul (nat_lit 6) ec53021_3397_1_411

@[reducible] noncomputable def ec53021_3397_1_420 :
    Nat :=
  Nat.mul (nat_lit 256) ec53021_3397_1_408

theorem ec53021_3397_1_479 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53021_3397_1_63 P C) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53021_3397_1_91 (ec53021_3397_1_63 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec53021_3397_1_91 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.zeroLinear ec53021_3397_1_91 ec53021_3397_1_57 Bool.false (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec53021_3397_1_34))) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLt ec53021_3397_1_34 (ec53021_3397_1_12 P C) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup.q_pos P C)).1

@[reducible] noncomputable def ec53021_3397_1_498 :
    Nat :=
  Nat.add ec53021_3397_1_339 ec53021_3397_1_322

@[reducible] noncomputable def ec53021_3397_1_501 :
    Nat :=
  Nat.add ec53021_3397_1_302 ec53021_3397_1_346

@[reducible] noncomputable def ec53021_3397_1_507 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 499199)) ec53021_3397_1_498

@[reducible] noncomputable def ec53021_3397_1_508 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 16582)) ec53021_3397_1_501

@[reducible] noncomputable def ec53021_3397_1_513 :
    Nat :=
  Nat.add ec53021_3397_1_332 ec53021_3397_1_357

@[reducible] noncomputable def ec53021_3397_1_516 :
    Nat :=
  Nat.add ec53021_3397_1_358 ec53021_3397_1_331

@[reducible] noncomputable def ec53021_3397_1_518 :
    Nat :=
  Nat.add ec53021_3397_1_306 ec53021_3397_1_376

@[reducible] noncomputable def ec53021_3397_1_522 :
    Nat :=
  ec53021_3397_1_16 ec53021_3397_1_516

@[reducible] noncomputable def ec53021_3397_1_523 :
    Nat :=
  ec53021_3397_1_8 ec53021_3397_1_518

@[reducible] noncomputable def ec53021_3397_1_531 :
    Nat :=
  Nat.add ec53021_3397_1_333 ec53021_3397_1_397

@[reducible] noncomputable def ec53021_3397_1_532 :
    Nat :=
  Nat.add ec53021_3397_1_370 ec53021_3397_1_354

@[reducible] noncomputable def ec53021_3397_1_533 :
    Nat :=
  Nat.add ec53021_3397_1_392 ec53021_3397_1_345

@[reducible] noncomputable def ec53021_3397_1_539 :
    Nat :=
  ec53021_3397_1_16 ec53021_3397_1_532

@[reducible] noncomputable def ec53021_3397_1_540 :
    Nat :=
  ec53021_3397_1_16 ec53021_3397_1_531

@[reducible] noncomputable def ec53021_3397_1_543 :
    Nat :=
  Nat.add ec53021_3397_1_399 ec53021_3397_1_351

@[reducible] noncomputable def ec53021_3397_1_544 :
    Nat :=
  ec53021_3397_1_8 ec53021_3397_1_533

@[reducible] noncomputable def ec53021_3397_1_547 :
    Nat :=
  Nat.add ec53021_3397_1_375 ec53021_3397_1_390

@[reducible] noncomputable def ec53021_3397_1_550 :
    Nat :=
  Nat.add ec53021_3397_1_350 ec53021_3397_1_420

@[reducible] noncomputable def ec53021_3397_1_553 :
    Nat :=
  Nat.add ec53021_3397_1_417 ec53021_3397_1_355

@[reducible] noncomputable def ec53021_3397_1_555 :
    Nat :=
  ec53021_3397_1_8 ec53021_3397_1_547

@[reducible] noncomputable def ec53021_3397_1_556 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1949)) ec53021_3397_1_550

@[reducible] noncomputable def ec53021_3397_1_559 :
    Nat :=
  ec53021_3397_1_8 ec53021_3397_1_553

@[reducible] noncomputable def ec53021_3397_1_575 :
    Nat :=
  Nat.add ec53021_3397_1_513 ec53021_3397_1_305

@[reducible] noncomputable def ec53021_3397_1_576 :
    Nat :=
  Nat.add ec53021_3397_1_325 ec53021_3397_1_508

@[reducible] noncomputable def ec53021_3397_1_577 :
    Nat :=
  ec53021_3397_1_8 ec53021_3397_1_575

@[reducible] noncomputable def ec53021_3397_1_594 :
    Nat :=
  Nat.add ec53021_3397_1_543 ec53021_3397_1_369

@[reducible] noncomputable def ec53021_3397_1_595 :
    Nat :=
  ec53021_3397_1_16 ec53021_3397_1_594

theorem ec53021_3397_1_599 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3397_1_327 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec53021_3397_1_342 P).1 (ec53021_3397_1_323 P).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53021_3397_1_307 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (ec53021_3397_1_308 P) (ec53021_3397_1_23 P))

@[reducible] noncomputable def ec53021_3397_1_618 :
    Nat :=
  Nat.add ec53021_3397_1_539 ec53021_3397_1_523

@[reducible] noncomputable def ec53021_3397_1_622 :
    Nat :=
  Nat.add ec53021_3397_1_507 ec53021_3397_1_559

@[reducible] noncomputable def ec53021_3397_1_638 :
    Nat :=
  Nat.add ec53021_3397_1_555 ec53021_3397_1_544

@[reducible] noncomputable def ec53021_3397_1_642 :
    Nat :=
  Nat.add ec53021_3397_1_556 ec53021_3397_1_576

@[reducible] noncomputable def ec53021_3397_1_647 :
    Nat :=
  Nat.add ec53021_3397_1_540 ec53021_3397_1_595

@[reducible] noncomputable def ec53021_3397_1_652 :
    Nat :=
  Nat.add ec53021_3397_1_522 ec53021_3397_1_618

theorem ec53021_3397_1_656 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3397_1_365 P) (ec53021_3397_1_63 P C)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ (ec53021_3397_1_412 P C).1 (ec53021_3397_1_599 P) (ec53021_3397_1_479 P C)

@[reducible] noncomputable def ec53021_3397_1_666 :
    Nat :=
  Nat.add ec53021_3397_1_577 ec53021_3397_1_622

theorem ec53021_3397_1_675 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53021_3397_1_32 P C i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53021_3397_1_430 P C) (ec53021_3397_1_32 P C i) (ec53021_3397_1_656 P C) (ec53021_3397_1_29 P C i)

theorem ec53021_3397_1_677 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17504508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17504508) ec53021_3397_1_276 (ec53021_3397_1_673 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17504508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17504508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17504508) ec53021_3397_1_276 (ec53021_3397_1_673 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3397_1_276 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 17504508) ec53021_3397_1_276 (ec53021_3397_1_673 P)

theorem ec53021_3397_1_678 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17504508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17504508) ec53021_3397_1_276 (ec53021_3397_1_673 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17504508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17504508) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17504508) ec53021_3397_1_276 (ec53021_3397_1_673 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 17504508) ec53021_3397_1_276 (ec53021_3397_1_673 P)

theorem ec53021_3397_1_680 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17504508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17504508) ec53021_3397_1_276 (ec53021_3397_1_673 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17504508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17504508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17504508) ec53021_3397_1_276 (ec53021_3397_1_673 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3397_1_276 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 17504508) ec53021_3397_1_276 (ec53021_3397_1_673 P)

theorem ec53021_3397_1_681 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17504508) ec53021_3397_1_276 (ec53021_3397_1_673 P) ec53021_3397_1_276 (ec53021_3397_1_673 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 17504508) ec53021_3397_1_276 (ec53021_3397_1_673 P)

theorem ec53021_3397_1_682 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3397_1_679 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3397_1_679 P) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3397_1_679 P) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec53021_3397_1_679 P)

theorem ec53021_3397_1_683 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3397_1_679 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3397_1_679 P) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3397_1_679 P) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec53021_3397_1_679 P)

theorem ec53021_3397_1_684 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3397_1_679 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3397_1_679 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3397_1_679 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec53021_3397_1_679 P)

theorem ec53021_3397_1_685 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3397_1_679 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3397_1_679 P) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3397_1_679 P) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53021_3397_1_679 P)

theorem ec53021_3397_1_686 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3397_1_679 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3397_1_679 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53021_3397_1_679 P)

theorem ec53021_3397_1_687 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3397_1_679 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3397_1_679 P) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53021_3397_1_679 P)

theorem ec53021_3397_1_688 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3397_1_679 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3397_1_679 P) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3397_1_679 P) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53021_3397_1_679 P)

theorem ec53021_3397_1_689 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3397_1_679 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3397_1_679 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec53021_3397_1_679 P)

theorem ec53021_3397_1_697 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3397_1_679 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53021_3397_1_257) ec53021_3397_1_339 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3397_1_679 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec53021_3397_1_257)) (Nat.mul n ec53021_3397_1_339) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3397_1_686 P ec53021_3397_1_257 ec53021_3397_1_339

@[reducible] noncomputable def ec53021_3397_1_698 :
    Nat :=
  Nat.add ec53021_3397_1_638 ec53021_3397_1_647

@[reducible] noncomputable def ec53021_3397_1_701 :
    Nat :=
  Nat.add ec53021_3397_1_642 ec53021_3397_1_652

@[reducible] noncomputable def ec53021_3397_1_716 :
    Nat :=
  Nat.add ec53021_3397_1_666 ec53021_3397_1_698

theorem ec53021_3397_1_723 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17504508) ec53021_3397_1_276 (ec53021_3397_1_673 P) ec53021_3397_1_270 (ec53021_3397_1_665 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3397_1_678 P ec53021_3397_1_270 ec53021_3397_1_28 (ec53021_3397_1_665 P) (ec53021_3397_1_681 P)

theorem ec53021_3397_1_731 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5643265718065882524728351784960) ec53021_3397_1_410 (ec53021_3397_1_728 P r C i) ec53021_3397_1_410 (ec53021_3397_1_728 P r C i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 5643265718065882524728351784960) ec53021_3397_1_410 (ec53021_3397_1_728 P r C i)

theorem ec53021_3397_1_732 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5643265718065882524728351784960) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5643265718065882524728351784960) ec53021_3397_1_410 (ec53021_3397_1_728 P r C i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5643265718065882524728351784960) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5643265718065882524728351784960) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5643265718065882524728351784960) ec53021_3397_1_410 (ec53021_3397_1_728 P r C i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3397_1_410 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 5643265718065882524728351784960) ec53021_3397_1_410 (ec53021_3397_1_728 P r C i)

theorem ec53021_3397_1_733 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5643265718065882524728351784960) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5643265718065882524728351784960) ec53021_3397_1_410 (ec53021_3397_1_728 P r C i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5643265718065882524728351784960) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5643265718065882524728351784960) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5643265718065882524728351784960) ec53021_3397_1_410 (ec53021_3397_1_728 P r C i)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3397_1_410 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 5643265718065882524728351784960) ec53021_3397_1_410 (ec53021_3397_1_728 P r C i)

theorem ec53021_3397_1_734 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5643265718065882524728351784960) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5643265718065882524728351784960) ec53021_3397_1_410 (ec53021_3397_1_728 P r C i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5643265718065882524728351784960) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5643265718065882524728351784960) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5643265718065882524728351784960) ec53021_3397_1_410 (ec53021_3397_1_728 P r C i) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 5643265718065882524728351784960) ec53021_3397_1_410 (ec53021_3397_1_728 P r C i)

theorem ec53021_3397_1_735 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3397_1_730 P r C i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3397_1_730 P r C i) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3397_1_730 P r C i) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec53021_3397_1_730 P r C i)

theorem ec53021_3397_1_736 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3397_1_730 P r C i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3397_1_730 P r C i) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53021_3397_1_730 P r C i)

theorem ec53021_3397_1_737 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3397_1_730 P r C i) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3397_1_730 P r C i) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3397_1_730 P r C i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec53021_3397_1_730 P r C i)

theorem ec53021_3397_1_738 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3397_1_730 P r C i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3397_1_730 P r C i) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3397_1_730 P r C i) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec53021_3397_1_730 P r C i)

theorem ec53021_3397_1_739 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3397_1_730 P r C i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3397_1_730 P r C i) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3397_1_730 P r C i) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53021_3397_1_730 P r C i)

theorem ec53021_3397_1_740 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3397_1_730 P r C i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3397_1_730 P r C i) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3397_1_730 P r C i) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec53021_3397_1_730 P r C i)

theorem ec53021_3397_1_741 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3397_1_730 P r C i) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3397_1_730 P r C i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec53021_3397_1_730 P r C i)

theorem ec53021_3397_1_742 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3397_1_730 P r C i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3397_1_730 P r C i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3397_1_730 P r C i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec53021_3397_1_730 P r C i)

theorem ec53021_3397_1_743 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3397_1_730 P r C i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3397_1_730 P r C i) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3397_1_730 P r C i) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53021_3397_1_730 P r C i)

theorem ec53021_3397_1_744 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3397_1_730 P r C i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3397_1_730 P r C i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53021_3397_1_730 P r C i)

theorem ec53021_3397_1_756 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17504508) ec53021_3397_1_276 (ec53021_3397_1_673 P) ec53021_3397_1_255 (ec53021_3397_1_655 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3397_1_678 P ec53021_3397_1_255 (ec53021_3397_1_27 P) (ec53021_3397_1_655 P) (ec53021_3397_1_723 P)

theorem ec53021_3397_1_757 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17504508) ec53021_3397_1_276 (ec53021_3397_1_673 P) ec53021_3397_1_240 (ec53021_3397_1_648 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3397_1_678 P ec53021_3397_1_240 (ec53021_3397_1_69 P) (ec53021_3397_1_648 P) (ec53021_3397_1_756 P)

theorem ec53021_3397_1_759 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17504508) ec53021_3397_1_276 (ec53021_3397_1_673 P) ec53021_3397_1_228 (ec53021_3397_1_630 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3397_1_678 P ec53021_3397_1_228 ec53021_3397_1_288 (ec53021_3397_1_630 P) (ec53021_3397_1_757 P)

theorem ec53021_3397_1_760 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17504508) ec53021_3397_1_276 (ec53021_3397_1_673 P) ec53021_3397_1_213 (ec53021_3397_1_596 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3397_1_678 P ec53021_3397_1_213 (ec53021_3397_1_259 P) (ec53021_3397_1_596 P) (ec53021_3397_1_759 P)

theorem ec53021_3397_1_761 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17504508) ec53021_3397_1_276 (ec53021_3397_1_673 P) ec53021_3397_1_186 (ec53021_3397_1_580 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3397_1_678 P ec53021_3397_1_186 ec53021_3397_1_31 (ec53021_3397_1_580 P) (ec53021_3397_1_760 P)

theorem ec53021_3397_1_762 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5643265718065882524728351784960) ec53021_3397_1_410 (ec53021_3397_1_728 P r C i) ec53021_3397_1_396 (ec53021_3397_1_727 P r C i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3397_1_734 P r C i ec53021_3397_1_396 (ec53021_3397_1_235 P r C) (ec53021_3397_1_727 P r C i) (ec53021_3397_1_731 P r C i)

theorem ec53021_3397_1_763 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17504508) ec53021_3397_1_276 (ec53021_3397_1_673 P)) (ec53021_3397_1_49 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3397_1_276 ec53021_3397_1_158) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3397_1_677 P ec53021_3397_1_158 (ec53021_3397_1_49 P) (ec53021_3397_1_565 P) (ec53021_3397_1_761 P)

theorem ec53021_3397_1_764 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17504508) ec53021_3397_1_276 (ec53021_3397_1_673 P) ec53021_3397_1_158 (ec53021_3397_1_565 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3397_1_678 P ec53021_3397_1_158 (ec53021_3397_1_49 P) (ec53021_3397_1_565 P) (ec53021_3397_1_761 P)

theorem ec53021_3397_1_765 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17504508) ec53021_3397_1_276 (ec53021_3397_1_673 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53021_3397_1_257) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3397_1_276 ec53021_3397_1_111) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3397_1_680 P ec53021_3397_1_111 ec53021_3397_1_257 (ec53021_3397_1_480 P) (ec53021_3397_1_764 P)

theorem ec53021_3397_1_766 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17504508) ec53021_3397_1_276 (ec53021_3397_1_673 P) ec53021_3397_1_111 (ec53021_3397_1_480 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3397_1_678 P ec53021_3397_1_111 ec53021_3397_1_257 (ec53021_3397_1_480 P) (ec53021_3397_1_764 P)

theorem ec53021_3397_1_767 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17504508) ec53021_3397_1_276 (ec53021_3397_1_673 P) ec53021_3397_1_83 ec53021_3397_1_317 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3397_1_678 P ec53021_3397_1_83 (ec53021_3397_1_262 P) ec53021_3397_1_317 (ec53021_3397_1_766 P)

theorem ec53021_3397_1_768 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17504508) ec53021_3397_1_276 (ec53021_3397_1_673 P) ec53021_3397_1_35 ec53021_3397_1_246 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3397_1_678 P ec53021_3397_1_35 ec53021_3397_1_24 ec53021_3397_1_246 (ec53021_3397_1_767 P)

theorem ec53021_3397_1_769 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17504508) ec53021_3397_1_276 (ec53021_3397_1_673 P) ec53021_3397_1_5 ec53021_3397_1_151 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3397_1_678 P ec53021_3397_1_5 ec53021_3397_1_33 ec53021_3397_1_151 (ec53021_3397_1_768 P)

theorem ec53021_3397_1_770 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5643265718065882524728351784960) ec53021_3397_1_410 (ec53021_3397_1_728 P r C i) ec53021_3397_1_391 (ec53021_3397_1_725 P r C i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3397_1_734 P r C i ec53021_3397_1_391 (ec53021_3397_1_511 P r C) (ec53021_3397_1_725 P r C i) (ec53021_3397_1_762 P r C i)

theorem ec53021_3397_1_771 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5643265718065882524728351784960) ec53021_3397_1_410 (ec53021_3397_1_728 P r C i) ec53021_3397_1_373 (ec53021_3397_1_724 P r C i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3397_1_734 P r C i ec53021_3397_1_373 (ec53021_3397_1_90 P C) (ec53021_3397_1_724 P r C i) (ec53021_3397_1_770 P r C i)

theorem ec53021_3397_1_773 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3397_1_679 P) ec53021_3397_1_33 ec53021_3397_1_305 → @Eq.{1} Real ec53021_3397_1_33 ec53021_3397_1_144 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3397_1_679 P) (Nat.add ec53021_3397_1_513 ec53021_3397_1_305) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3397_1_683 P ec53021_3397_1_144 ec53021_3397_1_33 ec53021_3397_1_513 ec53021_3397_1_305 (ec53021_3397_1_684 P ec53021_3397_1_54 ec53021_3397_1_31 ec53021_3397_1_332 ec53021_3397_1_357 (ec53021_3397_1_686 P ec53021_3397_1_24 ec53021_3397_1_321 (nat_lit 6) (ec53021_3397_1_680 P ec53021_3397_1_35 ec53021_3397_1_24 ec53021_3397_1_246 (ec53021_3397_1_767 P))) (ec53021_3397_1_680 P ec53021_3397_1_186 ec53021_3397_1_31 (ec53021_3397_1_580 P) (ec53021_3397_1_760 P)))

theorem ec53021_3397_1_774 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real ec53021_3397_1_24 ec53021_3397_1_257 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3397_1_679 P) (Nat.add ec53021_3397_1_339 ec53021_3397_1_322) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3397_1_683 P ec53021_3397_1_257 ec53021_3397_1_24 ec53021_3397_1_339 ec53021_3397_1_322 (ec53021_3397_1_765 P) (ec53021_3397_1_677 P ec53021_3397_1_35 ec53021_3397_1_24 ec53021_3397_1_246 (ec53021_3397_1_767 P))

theorem ec53021_3397_1_775 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3397_1_679 P) (Nat.add ec53021_3397_1_339 ec53021_3397_1_322) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3397_1_774 P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false)

theorem ec53021_3397_1_777 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3397_1_679 P) (Nat.mul (Nat.succ (nat_lit 499199)) ec53021_3397_1_498) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3397_1_687 P ec53021_3397_1_498 Bool.false (nat_lit 499199) (ec53021_3397_1_775 P)

theorem ec53021_3397_1_778 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_3397_1_27 P) ec53021_3397_1_267) (ec53021_3397_1_259 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3397_1_679 P) (Nat.add ec53021_3397_1_543 ec53021_3397_1_369) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3397_1_682 P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_3397_1_27 P) ec53021_3397_1_267) (ec53021_3397_1_259 P) ec53021_3397_1_543 ec53021_3397_1_369 (ec53021_3397_1_684 P (ec53021_3397_1_27 P) ec53021_3397_1_267 ec53021_3397_1_399 ec53021_3397_1_351 (ec53021_3397_1_680 P ec53021_3397_1_255 (ec53021_3397_1_27 P) (ec53021_3397_1_655 P) (ec53021_3397_1_723 P)) (ec53021_3397_1_697 P (nat_lit 1) (ec53021_3397_1_765 P))) (ec53021_3397_1_677 P ec53021_3397_1_213 (ec53021_3397_1_259 P) (ec53021_3397_1_596 P) (ec53021_3397_1_759 P))

theorem ec53021_3397_1_780 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5643265718065882524728351784960) ec53021_3397_1_410 (ec53021_3397_1_728 P r C i)) (ec53021_3397_1_374 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3397_1_410 ec53021_3397_1_364) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3397_1_733 P r C i ec53021_3397_1_364 (ec53021_3397_1_374 P) (ec53021_3397_1_722 P r C i) (ec53021_3397_1_771 P r C i)

theorem ec53021_3397_1_781 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5643265718065882524728351784960) ec53021_3397_1_410 (ec53021_3397_1_728 P r C i) ec53021_3397_1_364 (ec53021_3397_1_722 P r C i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3397_1_734 P r C i ec53021_3397_1_364 (ec53021_3397_1_374 P) (ec53021_3397_1_722 P r C i) (ec53021_3397_1_771 P r C i)

theorem ec53021_3397_1_782 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5643265718065882524728351784960) ec53021_3397_1_410 (ec53021_3397_1_728 P r C i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53021_3397_1_374 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3397_1_410 ec53021_3397_1_364) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3397_1_732 P r C i ec53021_3397_1_364 (ec53021_3397_1_374 P) (ec53021_3397_1_722 P r C i) (ec53021_3397_1_771 P r C i)

theorem ec53021_3397_1_783 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3397_1_679 P) ec53021_3397_1_559 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3397_1_679 P) (Nat.add ec53021_3397_1_507 ec53021_3397_1_559) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3397_1_685 P ec53021_3397_1_507 ec53021_3397_1_559 Bool.false Bool.false (ec53021_3397_1_777 P)

theorem ec53021_3397_1_785 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec53021_3397_1_99 ec53021_3397_1_268 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3397_1_679 P) (Nat.add ec53021_3397_1_302 ec53021_3397_1_346) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3397_1_688 P ec53021_3397_1_99 ec53021_3397_1_268 ec53021_3397_1_302 ec53021_3397_1_346 (ec53021_3397_1_686 P ec53021_3397_1_57 ec53021_3397_1_290 (nat_lit 69) (ec53021_3397_1_680 P (nat_lit 1) ec53021_3397_1_57 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17504508)) (ec53021_3397_1_769 P))) (ec53021_3397_1_689 P ec53021_3397_1_257 ec53021_3397_1_338 (nat_lit 100) (ec53021_3397_1_677 P ec53021_3397_1_111 ec53021_3397_1_257 (ec53021_3397_1_480 P) (ec53021_3397_1_764 P)))

theorem ec53021_3397_1_786 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3397_1_679 P) (Nat.add ec53021_3397_1_302 ec53021_3397_1_346) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3397_1_785 P OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1

theorem ec53021_3397_1_788 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3397_1_679 P) (Nat.mul (Nat.succ (nat_lit 16582)) ec53021_3397_1_501) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3397_1_687 P ec53021_3397_1_501 Bool.true (nat_lit 16582) (ec53021_3397_1_786 P)

theorem ec53021_3397_1_792 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5643265718065882524728351784960) ec53021_3397_1_410 (ec53021_3397_1_728 P r C i) ec53021_3397_1_356 (ec53021_3397_1_720 P r C i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3397_1_734 P r C i ec53021_3397_1_356 (ec53021_3397_1_443 P C) (ec53021_3397_1_720 P r C i) (ec53021_3397_1_781 P r C i)

theorem ec53021_3397_1_793 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5643265718065882524728351784960) ec53021_3397_1_410 (ec53021_3397_1_728 P r C i)) (ec53021_3397_1_443 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3397_1_410 ec53021_3397_1_356) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3397_1_733 P r C i ec53021_3397_1_356 (ec53021_3397_1_443 P C) (ec53021_3397_1_720 P r C i) (ec53021_3397_1_781 P r C i)

theorem ec53021_3397_1_794 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5643265718065882524728351784960) ec53021_3397_1_410 (ec53021_3397_1_728 P r C i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53021_3397_1_443 P C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3397_1_410 ec53021_3397_1_356) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3397_1_732 P r C i ec53021_3397_1_356 (ec53021_3397_1_443 P C) (ec53021_3397_1_720 P r C i) (ec53021_3397_1_781 P r C i)

theorem ec53021_3397_1_799 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5643265718065882524728351784960) ec53021_3397_1_410 (ec53021_3397_1_728 P r C i) ec53021_3397_1_349 (ec53021_3397_1_719 P r C i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3397_1_734 P r C i ec53021_3397_1_349 (ec53021_3397_1_261 P) (ec53021_3397_1_719 P r C i) (ec53021_3397_1_792 P r C i)

theorem ec53021_3397_1_800 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5643265718065882524728351784960) ec53021_3397_1_410 (ec53021_3397_1_728 P r C i)) (ec53021_3397_1_261 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3397_1_410 ec53021_3397_1_349) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3397_1_733 P r C i ec53021_3397_1_349 (ec53021_3397_1_261 P) (ec53021_3397_1_719 P r C i) (ec53021_3397_1_792 P r C i)

theorem ec53021_3397_1_801 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5643265718065882524728351784960) ec53021_3397_1_410 (ec53021_3397_1_728 P r C i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53021_3397_1_261 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3397_1_410 ec53021_3397_1_349) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3397_1_732 P r C i ec53021_3397_1_349 (ec53021_3397_1_261 P) (ec53021_3397_1_719 P r C i) (ec53021_3397_1_792 P r C i)

theorem ec53021_3397_1_802 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real ec53021_3397_1_33 ec53021_3397_1_144 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3397_1_679 P) (Nat.add ec53021_3397_1_513 ec53021_3397_1_305) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3397_1_773 P (ec53021_3397_1_677 P ec53021_3397_1_5 ec53021_3397_1_33 ec53021_3397_1_151 (ec53021_3397_1_768 P))

theorem ec53021_3397_1_803 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3397_1_679 P) (Nat.add ec53021_3397_1_513 ec53021_3397_1_305) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3397_1_802 P ec53021_3397_1_178

theorem ec53021_3397_1_805 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3397_1_679 P) (Nat.mul (Nat.succ (nat_lit 83199)) ec53021_3397_1_575) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3397_1_687 P ec53021_3397_1_575 Bool.false (nat_lit 83199) (ec53021_3397_1_803 P)

theorem ec53021_3397_1_809 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3397_1_679 P) ec53021_3397_1_622 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3397_1_679 P) (Nat.add ec53021_3397_1_577 ec53021_3397_1_622) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3397_1_685 P ec53021_3397_1_577 ec53021_3397_1_622 Bool.false Bool.false (ec53021_3397_1_805 P)

theorem ec53021_3397_1_811 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3397_1_679 P) (Nat.add ec53021_3397_1_507 ec53021_3397_1_559) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3397_1_783 P (ec53021_3397_1_687 P ec53021_3397_1_553 Bool.false (nat_lit 83199) (ec53021_3397_1_683 P ec53021_3397_1_66 ec53021_3397_1_31 ec53021_3397_1_417 ec53021_3397_1_355 (ec53021_3397_1_686 P ec53021_3397_1_28 ec53021_3397_1_411 (nat_lit 6) (ec53021_3397_1_680 P ec53021_3397_1_270 ec53021_3397_1_28 (ec53021_3397_1_665 P) (ec53021_3397_1_681 P))) (ec53021_3397_1_677 P ec53021_3397_1_186 ec53021_3397_1_31 (ec53021_3397_1_580 P) (ec53021_3397_1_760 P)) ec53021_3397_1_100))

theorem ec53021_3397_1_812 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5643265718065882524728351784960) ec53021_3397_1_410 (ec53021_3397_1_728 P r C i) ec53021_3397_1_337 (ec53021_3397_1_717 P r C i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3397_1_734 P r C i ec53021_3397_1_337 (ec53021_3397_1_298 P) (ec53021_3397_1_717 P r C i) (ec53021_3397_1_799 P r C i)

theorem ec53021_3397_1_813 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5643265718065882524728351784960) ec53021_3397_1_410 (ec53021_3397_1_728 P r C i)) (ec53021_3397_1_298 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3397_1_410 ec53021_3397_1_337) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3397_1_733 P r C i ec53021_3397_1_337 (ec53021_3397_1_298 P) (ec53021_3397_1_717 P r C i) (ec53021_3397_1_799 P r C i)

theorem ec53021_3397_1_814 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5643265718065882524728351784960) ec53021_3397_1_410 (ec53021_3397_1_728 P r C i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53021_3397_1_298 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3397_1_410 ec53021_3397_1_337) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3397_1_732 P r C i ec53021_3397_1_337 (ec53021_3397_1_298 P) (ec53021_3397_1_717 P r C i) (ec53021_3397_1_799 P r C i)

theorem ec53021_3397_1_820 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5643265718065882524728351784960) ec53021_3397_1_410 (ec53021_3397_1_728 P r C i) ec53021_3397_1_330 (ec53021_3397_1_713 P r C i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3397_1_734 P r C i ec53021_3397_1_330 (ec53021_3397_1_314 P) (ec53021_3397_1_713 P r C i) (ec53021_3397_1_812 P r C i)

theorem ec53021_3397_1_821 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5643265718065882524728351784960) ec53021_3397_1_410 (ec53021_3397_1_728 P r C i)) (ec53021_3397_1_314 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3397_1_410 ec53021_3397_1_330) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3397_1_733 P r C i ec53021_3397_1_330 (ec53021_3397_1_314 P) (ec53021_3397_1_713 P r C i) (ec53021_3397_1_812 P r C i)

theorem ec53021_3397_1_822 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5643265718065882524728351784960) ec53021_3397_1_410 (ec53021_3397_1_728 P r C i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53021_3397_1_314 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3397_1_410 ec53021_3397_1_330) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3397_1_732 P r C i ec53021_3397_1_330 (ec53021_3397_1_314 P) (ec53021_3397_1_713 P r C i) (ec53021_3397_1_812 P r C i)

theorem ec53021_3397_1_823 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3397_1_679 P) (Nat.add ec53021_3397_1_325 ec53021_3397_1_508) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3397_1_685 P ec53021_3397_1_325 ec53021_3397_1_508 Bool.true Bool.true (ec53021_3397_1_687 P ec53021_3397_1_301 Bool.true (nat_lit 1144226) (ec53021_3397_1_688 P OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53021_3397_1_57 (nat_lit 0) ec53021_3397_1_283 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec53021_3397_1_679 P)) (ec53021_3397_1_677 P (nat_lit 1) ec53021_3397_1_57 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17504508)) (ec53021_3397_1_769 P)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec53021_3397_1_788 P)

theorem ec53021_3397_1_828 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5643265718065882524728351784960) ec53021_3397_1_410 (ec53021_3397_1_728 P r C i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53021_3397_1_49 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3397_1_410 ec53021_3397_1_318) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3397_1_732 P r C i ec53021_3397_1_318 (ec53021_3397_1_49 P) (ec53021_3397_1_711 P r C i) (ec53021_3397_1_820 P r C i)

theorem ec53021_3397_1_829 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5643265718065882524728351784960) ec53021_3397_1_410 (ec53021_3397_1_728 P r C i)) (ec53021_3397_1_49 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3397_1_410 ec53021_3397_1_318) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3397_1_733 P r C i ec53021_3397_1_318 (ec53021_3397_1_49 P) (ec53021_3397_1_711 P r C i) (ec53021_3397_1_820 P r C i)

theorem ec53021_3397_1_830 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5643265718065882524728351784960) ec53021_3397_1_410 (ec53021_3397_1_728 P r C i) ec53021_3397_1_318 (ec53021_3397_1_711 P r C i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3397_1_734 P r C i ec53021_3397_1_318 (ec53021_3397_1_49 P) (ec53021_3397_1_711 P r C i) (ec53021_3397_1_820 P r C i)

theorem ec53021_3397_1_838 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5643265718065882524728351784960) ec53021_3397_1_410 (ec53021_3397_1_728 P r C i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53021_3397_1_262 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3397_1_410 ec53021_3397_1_303) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3397_1_732 P r C i ec53021_3397_1_303 (ec53021_3397_1_262 P) (ec53021_3397_1_707 P r C i) (ec53021_3397_1_830 P r C i)

theorem ec53021_3397_1_839 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5643265718065882524728351784960) ec53021_3397_1_410 (ec53021_3397_1_728 P r C i)) (ec53021_3397_1_262 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3397_1_410 ec53021_3397_1_303) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3397_1_733 P r C i ec53021_3397_1_303 (ec53021_3397_1_262 P) (ec53021_3397_1_707 P r C i) (ec53021_3397_1_830 P r C i)

theorem ec53021_3397_1_840 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5643265718065882524728351784960) ec53021_3397_1_410 (ec53021_3397_1_728 P r C i) ec53021_3397_1_303 (ec53021_3397_1_707 P r C i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3397_1_734 P r C i ec53021_3397_1_303 (ec53021_3397_1_262 P) (ec53021_3397_1_707 P r C i) (ec53021_3397_1_830 P r C i)

theorem ec53021_3397_1_844 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5643265718065882524728351784960) ec53021_3397_1_410 (ec53021_3397_1_728 P r C i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53021_3397_1_24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3397_1_410 ec53021_3397_1_291) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3397_1_732 P r C i ec53021_3397_1_291 ec53021_3397_1_24 (ec53021_3397_1_705 P r C i) (ec53021_3397_1_840 P r C i)

theorem ec53021_3397_1_845 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5643265718065882524728351784960) ec53021_3397_1_410 (ec53021_3397_1_728 P r C i)) ec53021_3397_1_24 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3397_1_410 ec53021_3397_1_291) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3397_1_733 P r C i ec53021_3397_1_291 ec53021_3397_1_24 (ec53021_3397_1_705 P r C i) (ec53021_3397_1_840 P r C i)

theorem ec53021_3397_1_846 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5643265718065882524728351784960) ec53021_3397_1_410 (ec53021_3397_1_728 P r C i) ec53021_3397_1_291 (ec53021_3397_1_705 P r C i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3397_1_734 P r C i ec53021_3397_1_291 ec53021_3397_1_24 (ec53021_3397_1_705 P r C i) (ec53021_3397_1_840 P r C i)

theorem ec53021_3397_1_853 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5643265718065882524728351784960) ec53021_3397_1_410 (ec53021_3397_1_728 P r C i) ec53021_3397_1_274 (ec53021_3397_1_702 P r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3397_1_734 P r C i ec53021_3397_1_274 (ec53021_3397_1_55 P C i) (ec53021_3397_1_702 P r) (ec53021_3397_1_846 P r C i)

theorem ec53021_3397_1_854 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5643265718065882524728351784960) ec53021_3397_1_410 (ec53021_3397_1_728 P r C i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53021_3397_1_55 P C i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3397_1_410 ec53021_3397_1_274) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3397_1_732 P r C i ec53021_3397_1_274 (ec53021_3397_1_55 P C i) (ec53021_3397_1_702 P r) (ec53021_3397_1_846 P r C i)

theorem ec53021_3397_1_855 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5643265718065882524728351784960) ec53021_3397_1_410 (ec53021_3397_1_728 P r C i)) (ec53021_3397_1_55 P C i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3397_1_410 ec53021_3397_1_274) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3397_1_733 P r C i ec53021_3397_1_274 (ec53021_3397_1_55 P C i) (ec53021_3397_1_702 P r) (ec53021_3397_1_846 P r C i)

theorem ec53021_3397_1_856 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3397_1_679 P) (Nat.add ec53021_3397_1_556 ec53021_3397_1_576) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3397_1_685 P ec53021_3397_1_556 ec53021_3397_1_576 Bool.false Bool.true (ec53021_3397_1_687 P ec53021_3397_1_550 Bool.false (nat_lit 1949) (ec53021_3397_1_682 P ec53021_3397_1_263 ec53021_3397_1_61 ec53021_3397_1_350 ec53021_3397_1_420 (ec53021_3397_1_697 P (nat_lit 594) (ec53021_3397_1_765 P)) (ec53021_3397_1_689 P ec53021_3397_1_28 ec53021_3397_1_408 (nat_lit 256) (ec53021_3397_1_677 P ec53021_3397_1_270 ec53021_3397_1_28 (ec53021_3397_1_665 P) (ec53021_3397_1_681 P))) ec53021_3397_1_179)) (ec53021_3397_1_823 P)

theorem ec53021_3397_1_857 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3397_1_679 P) ec53021_3397_1_652 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3397_1_679 P) (Nat.add ec53021_3397_1_642 ec53021_3397_1_652) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3397_1_685 P ec53021_3397_1_642 ec53021_3397_1_652 Bool.true Bool.false (ec53021_3397_1_856 P)

theorem ec53021_3397_1_859 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5643265718065882524728351784960) ec53021_3397_1_410 (ec53021_3397_1_728 P r C i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53021_3397_1_403 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3397_1_410 ec53021_3397_1_265) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3397_1_732 P r C i ec53021_3397_1_265 (ec53021_3397_1_403 P) (ec53021_3397_1_696 P r) (ec53021_3397_1_853 P r C i)

theorem ec53021_3397_1_860 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5643265718065882524728351784960) ec53021_3397_1_410 (ec53021_3397_1_728 P r C i) ec53021_3397_1_265 (ec53021_3397_1_696 P r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3397_1_734 P r C i ec53021_3397_1_265 (ec53021_3397_1_403 P) (ec53021_3397_1_696 P r) (ec53021_3397_1_853 P r C i)

theorem ec53021_3397_1_861 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5643265718065882524728351784960) ec53021_3397_1_410 (ec53021_3397_1_728 P r C i)) (ec53021_3397_1_403 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3397_1_410 ec53021_3397_1_265) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3397_1_733 P r C i ec53021_3397_1_265 (ec53021_3397_1_403 P) (ec53021_3397_1_696 P r) (ec53021_3397_1_853 P r C i)

theorem ec53021_3397_1_864 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5643265718065882524728351784960) ec53021_3397_1_410 (ec53021_3397_1_728 P r C i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3397_1_410 ec53021_3397_1_254) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3397_1_733 P r C i ec53021_3397_1_254 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec53021_3397_1_692 P r) (ec53021_3397_1_860 P r C i)

theorem ec53021_3397_1_865 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5643265718065882524728351784960) ec53021_3397_1_410 (ec53021_3397_1_728 P r C i) ec53021_3397_1_254 (ec53021_3397_1_692 P r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3397_1_734 P r C i ec53021_3397_1_254 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec53021_3397_1_692 P r) (ec53021_3397_1_860 P r C i)

theorem ec53021_3397_1_866 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5643265718065882524728351784960) ec53021_3397_1_410 (ec53021_3397_1_728 P r C i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3397_1_410 ec53021_3397_1_254) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3397_1_732 P r C i ec53021_3397_1_254 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec53021_3397_1_692 P r) (ec53021_3397_1_860 P r C i)

theorem ec53021_3397_1_871 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5643265718065882524728351784960) ec53021_3397_1_410 (ec53021_3397_1_728 P r C i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53021_3397_1_251 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3397_1_410 ec53021_3397_1_237) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3397_1_732 P r C i ec53021_3397_1_237 (ec53021_3397_1_251 P) (ec53021_3397_1_676 P r) (ec53021_3397_1_865 P r C i)

theorem ec53021_3397_1_872 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5643265718065882524728351784960) ec53021_3397_1_410 (ec53021_3397_1_728 P r C i) ec53021_3397_1_237 (ec53021_3397_1_676 P r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3397_1_734 P r C i ec53021_3397_1_237 (ec53021_3397_1_251 P) (ec53021_3397_1_676 P r) (ec53021_3397_1_865 P r C i)

theorem ec53021_3397_1_873 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5643265718065882524728351784960) ec53021_3397_1_410 (ec53021_3397_1_728 P r C i)) (ec53021_3397_1_251 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3397_1_410 ec53021_3397_1_237) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3397_1_733 P r C i ec53021_3397_1_237 (ec53021_3397_1_251 P) (ec53021_3397_1_676 P r) (ec53021_3397_1_865 P r C i)

theorem ec53021_3397_1_879 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5643265718065882524728351784960) ec53021_3397_1_410 (ec53021_3397_1_728 P r C i) ec53021_3397_1_229 (ec53021_3397_1_669 P r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3397_1_734 P r C i ec53021_3397_1_229 (ec53021_3397_1_250 P) (ec53021_3397_1_669 P r) (ec53021_3397_1_872 P r C i)

theorem ec53021_3397_1_880 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5643265718065882524728351784960) ec53021_3397_1_410 (ec53021_3397_1_728 P r C i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53021_3397_1_250 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3397_1_410 ec53021_3397_1_229) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3397_1_732 P r C i ec53021_3397_1_229 (ec53021_3397_1_250 P) (ec53021_3397_1_669 P r) (ec53021_3397_1_872 P r C i)

theorem ec53021_3397_1_881 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5643265718065882524728351784960) ec53021_3397_1_410 (ec53021_3397_1_728 P r C i)) (ec53021_3397_1_250 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3397_1_410 ec53021_3397_1_229) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3397_1_733 P r C i ec53021_3397_1_229 (ec53021_3397_1_250 P) (ec53021_3397_1_669 P r) (ec53021_3397_1_872 P r C i)

theorem ec53021_3397_1_884 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3397_1_679 P) (Nat.add ec53021_3397_1_577 ec53021_3397_1_622) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3397_1_809 P (ec53021_3397_1_811 P)

theorem ec53021_3397_1_888 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3397_1_679 P) ec53021_3397_1_698 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3397_1_679 P) (Nat.add ec53021_3397_1_666 ec53021_3397_1_698) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3397_1_685 P ec53021_3397_1_666 ec53021_3397_1_698 Bool.false Bool.false (ec53021_3397_1_884 P)

theorem ec53021_3397_1_889 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5643265718065882524728351784960) ec53021_3397_1_410 (ec53021_3397_1_728 P r C i)) (ec53021_3397_1_319 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3397_1_410 ec53021_3397_1_211) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3397_1_733 P r C i ec53021_3397_1_211 (ec53021_3397_1_319 P) (ec53021_3397_1_649 P r) (ec53021_3397_1_879 P r C i)

theorem ec53021_3397_1_890 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5643265718065882524728351784960) ec53021_3397_1_410 (ec53021_3397_1_728 P r C i) ec53021_3397_1_211 (ec53021_3397_1_649 P r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3397_1_734 P r C i ec53021_3397_1_211 (ec53021_3397_1_319 P) (ec53021_3397_1_649 P r) (ec53021_3397_1_879 P r C i)

theorem ec53021_3397_1_891 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5643265718065882524728351784960) ec53021_3397_1_410 (ec53021_3397_1_728 P r C i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53021_3397_1_319 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3397_1_410 ec53021_3397_1_211) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3397_1_732 P r C i ec53021_3397_1_211 (ec53021_3397_1_319 P) (ec53021_3397_1_649 P r) (ec53021_3397_1_879 P r C i)

theorem ec53021_3397_1_895 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5643265718065882524728351784960) ec53021_3397_1_410 (ec53021_3397_1_728 P r C i) ec53021_3397_1_197 (ec53021_3397_1_628 P r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3397_1_734 P r C i ec53021_3397_1_197 (ec53021_3397_1_395 P) (ec53021_3397_1_628 P r) (ec53021_3397_1_890 P r C i)

theorem ec53021_3397_1_896 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5643265718065882524728351784960) ec53021_3397_1_410 (ec53021_3397_1_728 P r C i)) (ec53021_3397_1_395 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3397_1_410 ec53021_3397_1_197) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3397_1_733 P r C i ec53021_3397_1_197 (ec53021_3397_1_395 P) (ec53021_3397_1_628 P r) (ec53021_3397_1_890 P r C i)

theorem ec53021_3397_1_897 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5643265718065882524728351784960) ec53021_3397_1_410 (ec53021_3397_1_728 P r C i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53021_3397_1_395 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3397_1_410 ec53021_3397_1_197) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3397_1_732 P r C i ec53021_3397_1_197 (ec53021_3397_1_395 P) (ec53021_3397_1_628 P r) (ec53021_3397_1_890 P r C i)

theorem ec53021_3397_1_900 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5643265718065882524728351784960) ec53021_3397_1_410 (ec53021_3397_1_728 P r C i) ec53021_3397_1_159 (ec53021_3397_1_612 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3397_1_734 P r C i ec53021_3397_1_159 (ec53021_3397_1_50 P r) (ec53021_3397_1_612 P) (ec53021_3397_1_895 P r C i)

theorem ec53021_3397_1_901 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5643265718065882524728351784960) ec53021_3397_1_410 (ec53021_3397_1_728 P r C i)) (ec53021_3397_1_50 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3397_1_410 ec53021_3397_1_159) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3397_1_733 P r C i ec53021_3397_1_159 (ec53021_3397_1_50 P r) (ec53021_3397_1_612 P) (ec53021_3397_1_895 P r C i)

theorem ec53021_3397_1_902 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5643265718065882524728351784960) ec53021_3397_1_410 (ec53021_3397_1_728 P r C i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53021_3397_1_50 P r)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3397_1_410 ec53021_3397_1_159) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3397_1_732 P r C i ec53021_3397_1_159 (ec53021_3397_1_50 P r) (ec53021_3397_1_612 P) (ec53021_3397_1_895 P r C i)

theorem ec53021_3397_1_908 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5643265718065882524728351784960) ec53021_3397_1_410 (ec53021_3397_1_728 P r C i)) ec53021_3397_1_257 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3397_1_410 ec53021_3397_1_129) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3397_1_733 P r C i ec53021_3397_1_129 ec53021_3397_1_257 (ec53021_3397_1_585 P) (ec53021_3397_1_900 P r C i)

theorem ec53021_3397_1_909 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5643265718065882524728351784960) ec53021_3397_1_410 (ec53021_3397_1_728 P r C i) ec53021_3397_1_129 (ec53021_3397_1_585 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3397_1_734 P r C i ec53021_3397_1_129 ec53021_3397_1_257 (ec53021_3397_1_585 P) (ec53021_3397_1_900 P r C i)

theorem ec53021_3397_1_910 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5643265718065882524728351784960) ec53021_3397_1_410 (ec53021_3397_1_728 P r C i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53021_3397_1_257) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3397_1_410 ec53021_3397_1_129) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3397_1_732 P r C i ec53021_3397_1_129 ec53021_3397_1_257 (ec53021_3397_1_585 P) (ec53021_3397_1_900 P r C i)

theorem ec53021_3397_1_915 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5643265718065882524728351784960) ec53021_3397_1_410 (ec53021_3397_1_728 P r C i)) (ec53021_3397_1_26 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3397_1_410 ec53021_3397_1_85) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3397_1_733 P r C i ec53021_3397_1_85 (ec53021_3397_1_26 P) (ec53021_3397_1_578 P) (ec53021_3397_1_909 P r C i)

theorem ec53021_3397_1_916 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5643265718065882524728351784960) ec53021_3397_1_410 (ec53021_3397_1_728 P r C i) ec53021_3397_1_85 (ec53021_3397_1_578 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3397_1_734 P r C i ec53021_3397_1_85 (ec53021_3397_1_26 P) (ec53021_3397_1_578 P) (ec53021_3397_1_909 P r C i)

theorem ec53021_3397_1_917 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5643265718065882524728351784960) ec53021_3397_1_410 (ec53021_3397_1_728 P r C i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53021_3397_1_26 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3397_1_410 ec53021_3397_1_85) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3397_1_732 P r C i ec53021_3397_1_85 (ec53021_3397_1_26 P) (ec53021_3397_1_578 P) (ec53021_3397_1_909 P r C i)

theorem ec53021_3397_1_922 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5643265718065882524728351784960) ec53021_3397_1_410 (ec53021_3397_1_728 P r C i)) (ec53021_3397_1_336 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3397_1_410 ec53021_3397_1_53) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3397_1_733 P r C i ec53021_3397_1_53 (ec53021_3397_1_336 P) (ec53021_3397_1_490 P) (ec53021_3397_1_916 P r C i)

theorem ec53021_3397_1_923 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5643265718065882524728351784960) ec53021_3397_1_410 (ec53021_3397_1_728 P r C i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53021_3397_1_336 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3397_1_410 ec53021_3397_1_53) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3397_1_732 P r C i ec53021_3397_1_53 (ec53021_3397_1_336 P) (ec53021_3397_1_490 P) (ec53021_3397_1_916 P r C i)

theorem ec53021_3397_1_924 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5643265718065882524728351784960) ec53021_3397_1_410 (ec53021_3397_1_728 P r C i) ec53021_3397_1_53 (ec53021_3397_1_490 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3397_1_734 P r C i ec53021_3397_1_53 (ec53021_3397_1_336 P) (ec53021_3397_1_490 P) (ec53021_3397_1_916 P r C i)

theorem ec53021_3397_1_928 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5643265718065882524728351784960) ec53021_3397_1_410 (ec53021_3397_1_728 P r C i) ec53021_3397_1_18 ec53021_3397_1_166 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3397_1_734 P r C i ec53021_3397_1_18 (ec53021_3397_1_409 P) ec53021_3397_1_166 (ec53021_3397_1_924 P r C i)

theorem ec53021_3397_1_929 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5643265718065882524728351784960) ec53021_3397_1_410 (ec53021_3397_1_728 P r C i)) (ec53021_3397_1_409 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3397_1_410 ec53021_3397_1_18) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3397_1_733 P r C i ec53021_3397_1_18 (ec53021_3397_1_409 P) ec53021_3397_1_166 (ec53021_3397_1_924 P r C i)

theorem ec53021_3397_1_930 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5643265718065882524728351784960) ec53021_3397_1_410 (ec53021_3397_1_728 P r C i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53021_3397_1_409 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3397_1_410 ec53021_3397_1_18) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3397_1_732 P r C i ec53021_3397_1_18 (ec53021_3397_1_409 P) ec53021_3397_1_166 (ec53021_3397_1_924 P r C i)

theorem ec53021_3397_1_932 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5643265718065882524728351784960) ec53021_3397_1_410 (ec53021_3397_1_728 P r C i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53021_3397_1_57) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3397_1_410 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3397_1_732 P r C i (nat_lit 1) ec53021_3397_1_57 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5643265718065882524728351784960)) (ec53021_3397_1_928 P r C i)

theorem ec53021_3397_1_933 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5643265718065882524728351784960) ec53021_3397_1_410 (ec53021_3397_1_728 P r C i)) ec53021_3397_1_57 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3397_1_410 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3397_1_733 P r C i (nat_lit 1) ec53021_3397_1_57 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5643265718065882524728351784960)) (ec53021_3397_1_928 P r C i)

theorem ec53021_3397_1_1038 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53021_3397_1_32 P C i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3397_1_675 P C i

theorem ec53021_3397_1_1040 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3397_1_730 P r C i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3397_1_730 P r C i) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3397_1_730 P r C i) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3397_1_739 P r C i

theorem ec53021_3397_1_1041 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3397_1_730 P r C i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3397_1_730 P r C i) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3397_1_736 P r C i

theorem ec53021_3397_1_1042 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), Not (@LE.le.{0} Real Real.instLE (ec53021_3397_1_506 P r C) (ec53021_3397_1_32 P C i)) → @LT.lt.{0} Real Real.instLT (ec53021_3397_1_1037 P C i) (ec53021_3397_1_1039 P r C) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (h : Not (@LE.le.{0} Real Real.instLE (ec53021_3397_1_506 P r C) (ec53021_3397_1_32 P C i))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec53021_3397_1_1039 P r C) (ec53021_3397_1_1037 P C i) h

@[reducible] noncomputable def ec53021_3611_1_411 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3611_1_405

end Plan

/-! ## Assembling on common lists -/

/-! ## Invoking the construction at sufficiently large q -/

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end


