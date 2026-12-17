-- Prove2me | Definitions.hex_f2.hex_0e.Def_OAIQ844VE580
-- name    : OAIQ844VE580
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-17T07:20:09.395327+00:00
-- url     : https://prove2.me/theorems/f20e2553-c118-53af-9ee3-79d3d5ff8a82
-- title:
--   Definitions bundle OAIQ844VE580 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 606 declarations of OpenAI's Lean: 300 definitions and 306 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_2924_1_114`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_2924_1_115`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_2924_1_116`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_2924_1_119`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_2924_1_121`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_2924_1_122`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_2924_1_124`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_2924_1_125`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_2924_1_126`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_2924_1_129`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_2924_1_133`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_2924_1_134`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_2924_1_135`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_2924_1_136`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_2924_1_137`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_2924_1_139`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_2924_1_140`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_2924_1_141`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_2924_1_143`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_2924_1_144`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_2924_1_146`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_2924_1_147`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_2924_1_148`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_2924_1_149`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_2924_1_151`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_2924_1_152`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_2924_1_153`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_2924_1_154`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_2924_1_156`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_2924_1_157`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_2924_1_158`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_2924_1_159`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_2924_1_160`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_2924_1_162`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_2924_1_164`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_2924_1_165`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_2924_1_166`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_2924_1_167`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_2924_1_168`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_2924_1_172` and 260 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Obstruction_NetworkExistence`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/NetworkExistence.lean).
--
--   **Imports.** It imports the bundle `OAIQ844VE568` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE585` and `OAIQ844VE586`.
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
import Definitions.hex_94.hex_76.Def_OAIQ844VE568

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_NetworkExistence
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatMstar _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN_1 _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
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

@[reducible] noncomputable def ec53021_2221_1_111 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_2221_1_109

@[reducible] noncomputable def ec53021_2221_1_112 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_2221_1_109

@[reducible] noncomputable def ec53021_2221_1_116 :
    Nat :=
  ec53021_2221_1_112 (nat_lit 1)

@[reducible] noncomputable def ec53021_2221_1_117 :
    Nat :=
  ec53021_2221_1_111 (nat_lit 1)

@[reducible] noncomputable def ec53021_2221_1_123 :
    Nat :=
  Nat.mul (nat_lit 69) ec53021_2221_1_116

@[reducible] noncomputable def ec53021_2221_1_125 :
    Nat :=
  Nat.add (nat_lit 0) ec53021_2221_1_117

@[reducible] noncomputable def ec53021_2221_1_126 :
    Nat :=
  ec53021_2221_1_111 ec53021_2221_1_7

@[reducible] noncomputable def ec53021_2221_1_137 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 206)) ec53021_2221_1_125

@[reducible] noncomputable def ec53021_2221_1_141 :
    Nat :=
  ec53021_2221_1_112 ec53021_2221_1_35

@[reducible] noncomputable def ec53021_2221_1_142 :
    Nat :=
  ec53021_2221_1_111 ec53021_2221_1_35

@[reducible] noncomputable def ec53021_2221_1_146 :
    Nat :=
  Nat.mul (nat_lit 100) ec53021_2221_1_142

@[reducible] noncomputable def ec53021_2221_1_149 :
    Nat :=
  ec53021_2221_1_112 ec53021_2221_1_51

@[reducible] noncomputable def ec53021_2221_1_151 :
    Nat :=
  Nat.mul (nat_lit 9) ec53021_2221_1_141

@[reducible] noncomputable def ec53021_2221_1_155 :
    Nat :=
  ec53021_2221_1_112 ec53021_2221_1_57

@[reducible] noncomputable def ec53021_2221_1_157 :
    Nat :=
  ec53021_2221_1_111 ec53021_2221_1_64

@[reducible] noncomputable def ec53021_2221_1_163 :
    Nat :=
  Nat.mul (nat_lit 6) ec53021_2221_1_157

@[reducible] noncomputable def ec53021_2221_1_165 :
    Nat :=
  ec53021_2221_1_111 ec53021_2221_1_72

@[reducible] noncomputable def ec53021_2221_1_168 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_2221_1_164

@[reducible] noncomputable def ec53021_2221_1_169 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_2221_1_164

@[reducible] noncomputable def ec53021_2221_1_171 :
    Nat :=
  ec53021_2221_1_168 (nat_lit 1)

@[reducible] noncomputable def ec53021_2221_1_173 :
    Nat :=
  ec53021_2221_1_112 ec53021_2221_1_74

@[reducible] noncomputable def ec53021_2221_1_180 :
    Nat :=
  ec53021_2221_1_112 ec53021_2221_1_77

@[reducible] noncomputable def ec53021_2221_1_182 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec53021_2221_1_171

@[reducible] noncomputable def ec53021_2221_1_186 :
    Nat :=
  ec53021_2221_1_169 ec53021_2221_1_5

@[reducible] noncomputable def ec53021_2221_1_190 :
    Nat :=
  ec53021_2221_1_111 ec53021_2221_1_84

@[reducible] noncomputable def ec53021_2221_1_192 :
    Nat :=
  ec53021_2221_1_169 ec53021_2221_1_22

@[reducible] noncomputable def ec53021_2221_1_193 :
    Nat :=
  ec53021_2221_1_168 ec53021_2221_1_22

@[reducible] noncomputable def ec53021_2221_1_200 :
    Nat :=
  ec53021_2221_1_112 ec53021_2221_1_94

@[reducible] noncomputable def ec53021_2221_1_205 :
    Nat :=
  ec53021_2221_1_111 ec53021_2221_1_94

@[reducible] noncomputable def ec53021_2221_1_208 :
    Nat :=
  ec53021_2221_1_168 ec53021_2221_1_54

@[reducible] noncomputable def ec53021_2221_1_212 :
    Nat :=
  ec53021_2221_1_111 ec53021_2221_1_100

@[reducible] noncomputable def ec53021_2221_1_215 :
    Nat :=
  Nat.mul (nat_lit 196) ec53021_2221_1_200

@[reducible] noncomputable def ec53021_2221_1_216 :
    Nat :=
  Nat.mul (nat_lit 200) ec53021_2221_1_205

@[reducible] noncomputable def ec53021_2221_1_220 :
    Nat :=
  ec53021_2221_1_112 ec53021_2221_1_106

@[reducible] noncomputable def ec53021_2221_1_229 :
    Nat :=
  ec53021_2221_1_169 ec53021_2221_1_71

theorem ec53021_2221_1_247 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec53021_2221_1_243 P))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec53021_2221_1_243 P))) (ec53021_2221_1_243 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec53021_2221_1_243 P)

@[reducible] noncomputable def ec53021_2221_1_251 :
    Nat :=
  ec53021_2221_1_168 ec53021_2221_1_98

@[reducible] noncomputable def ec53021_2221_1_254 :
    Nat :=
  Nat.add ec53021_2221_1_123 ec53021_2221_1_146

@[reducible] noncomputable def ec53021_2221_1_259 :
    Nat :=
  ec53021_2221_1_168 ec53021_2221_1_110

@[reducible] noncomputable def ec53021_2221_1_260 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2)) ec53021_2221_1_254

@[reducible] noncomputable def ec53021_2221_1_262 :
    Nat :=
  ec53021_2221_1_169 ec53021_2221_1_115

@[reducible] noncomputable def ec53021_2221_1_263 :
    Nat :=
  ec53021_2221_1_168 ec53021_2221_1_115

@[reducible] noncomputable def ec53021_2221_1_265 :
    Nat :=
  ec53021_2221_1_169 ec53021_2221_1_124

@[reducible] noncomputable def ec53021_2221_1_266 :
    Nat :=
  Nat.mul (nat_lit 65536) ec53021_2221_1_262

@[reducible] noncomputable def ec53021_2221_1_269 :
    Nat :=
  ec53021_2221_1_169 ec53021_2221_1_134

@[reducible] noncomputable def ec53021_2221_1_282 :
    Nat :=
  ec53021_2221_1_168 ec53021_2221_1_156

@[reducible] noncomputable def ec53021_2221_1_283 :
    Nat :=
  Nat.add ec53021_2221_1_173 ec53021_2221_1_151

@[reducible] noncomputable def ec53021_2221_1_291 :
    Nat :=
  ec53021_2221_1_169 ec53021_2221_1_158

@[reducible] noncomputable def ec53021_2221_1_292 :
    Nat :=
  Nat.add ec53021_2221_1_215 ec53021_2221_1_126

@[reducible] noncomputable def ec53021_2221_1_296 :
    Nat :=
  ec53021_2221_1_1 ec53021_2221_1_292

@[reducible] noncomputable def ec53021_2221_1_302 :
    Nat :=
  Nat.add ec53021_2221_1_220 ec53021_2221_1_155

@[reducible] noncomputable def ec53021_2221_1_304 :
    Nat :=
  ec53021_2221_1_1 ec53021_2221_1_302

@[reducible] noncomputable def ec53021_2221_1_306 :
    Nat :=
  Nat.add ec53021_2221_1_180 ec53021_2221_1_216

@[reducible] noncomputable def ec53021_2221_1_308 :
    Nat :=
  Nat.add ec53021_2221_1_193 ec53021_2221_1_208

@[reducible] noncomputable def ec53021_2221_1_309 :
    Nat :=
  Nat.add ec53021_2221_1_212 ec53021_2221_1_190

@[reducible] noncomputable def ec53021_2221_1_312 :
    Nat :=
  ec53021_2221_1_1 ec53021_2221_1_306

@[reducible] noncomputable def ec53021_2221_1_313 :
    Nat :=
  ec53021_2221_1_1 ec53021_2221_1_309

@[reducible] noncomputable def ec53021_2221_1_315 :
    Nat :=
  Nat.add ec53021_2221_1_137 ec53021_2221_1_260

@[reducible] noncomputable def ec53021_2221_1_322 :
    Nat :=
  Nat.add ec53021_2221_1_259 ec53021_2221_1_182

@[reducible] noncomputable def ec53021_2221_1_326 :
    Nat :=
  Nat.add ec53021_2221_1_229 ec53021_2221_1_251

@[reducible] noncomputable def ec53021_2221_1_328 :
    Nat :=
  Nat.add ec53021_2221_1_265 ec53021_2221_1_193

@[reducible] noncomputable def ec53021_2221_1_329 :
    Nat :=
  Nat.add ec53021_2221_1_269 ec53021_2221_1_186

@[reducible] noncomputable def ec53021_2221_1_334 :
    Nat :=
  Nat.add ec53021_2221_1_283 ec53021_2221_1_165

@[reducible] noncomputable def ec53021_2221_1_335 :
    Nat :=
  ec53021_2221_1_10 ec53021_2221_1_326

@[reducible] noncomputable def ec53021_2221_1_337 :
    Nat :=
  ec53021_2221_1_3 ec53021_2221_1_328

@[reducible] noncomputable def ec53021_2221_1_340 :
    Nat :=
  ec53021_2221_1_1 ec53021_2221_1_334

@[reducible] noncomputable def ec53021_2221_1_343 :
    Nat :=
  Nat.add ec53021_2221_1_192 ec53021_2221_1_282

@[reducible] noncomputable def ec53021_2221_1_347 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 156709683199)) ec53021_2221_1_343

@[reducible] noncomputable def ec53021_2221_1_367 :
    Nat :=
  Nat.add ec53021_2221_1_304 ec53021_2221_1_296

@[reducible] noncomputable def ec53021_2221_1_368 :
    Nat :=
  Nat.add ec53021_2221_1_291 ec53021_2221_1_308

@[reducible] noncomputable def ec53021_2221_1_369 :
    Nat :=
  ec53021_2221_1_8 ec53021_2221_1_368

@[reducible] noncomputable def ec53021_2221_1_370 :
    Nat :=
  Nat.add ec53021_2221_1_266 ec53021_2221_1_322

@[reducible] noncomputable def ec53021_2221_1_371 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 12199)) ec53021_2221_1_370

@[reducible] noncomputable def ec53021_2221_1_372 :
    Nat :=
  Nat.add ec53021_2221_1_329 ec53021_2221_1_263

@[reducible] noncomputable def ec53021_2221_1_374 :
    Nat :=
  ec53021_2221_1_8 ec53021_2221_1_372

@[reducible] noncomputable def ec53021_2221_1_376 :
    Nat :=
  Nat.add ec53021_2221_1_312 ec53021_2221_1_313

@[reducible] noncomputable def ec53021_2221_1_381 :
    Nat :=
  Nat.add ec53021_2221_1_340 ec53021_2221_1_315

@[reducible] noncomputable def ec53021_2221_1_384 :
    Nat :=
  Nat.add ec53021_2221_1_335 ec53021_2221_1_347

@[reducible] noncomputable def ec53021_2221_1_397 :
    Nat :=
  Nat.add ec53021_2221_1_337 ec53021_2221_1_384

@[reducible] noncomputable def ec53021_2221_1_398 :
    Nat :=
  Nat.add ec53021_2221_1_376 ec53021_2221_1_367

@[reducible] noncomputable def ec53021_2221_1_399 :
    Nat :=
  Nat.add ec53021_2221_1_374 ec53021_2221_1_371

theorem ec53021_2221_1_416 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_411 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_411 P) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53021_2221_1_411 P)

theorem ec53021_2221_1_418 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_411 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_411 P) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_411 P) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53021_2221_1_411 P)

@[reducible] noncomputable def ec53021_2221_1_425 :
    Nat :=
  Nat.add ec53021_2221_1_369 ec53021_2221_1_399

@[reducible] noncomputable def ec53021_2221_1_427 :
    Nat :=
  Nat.add ec53021_2221_1_381 ec53021_2221_1_398

theorem ec53021_2566_1_5 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) (@OfNat.ofNat.{0} Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))) (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.ABC.Scale.hS (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)

theorem ec53021_2566_1_20 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (n : Nat), @Eq.{1} Bool (Nat.ble (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_2566_1_7 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec53021_2566_1_7 P) n)) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_2566_1_7 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec53021_2566_1_7 P) n)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec53021_2566_1_7 P) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53021_2566_1_7 P)))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_2566_1_7 P) → @LE.le.{0} Real Real.instLE (ec53021_2566_1_7 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec53021_2566_1_7 P) n) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.true (ec53021_2566_1_7 P)

@[reducible] noncomputable def ec53021_2566_1_22 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_2566_1_16

@[reducible] noncomputable def ec53021_2566_1_23 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_2566_1_14

@[reducible] noncomputable def ec53021_2566_1_25 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_2566_1_16

@[reducible] noncomputable def ec53021_2566_1_28 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_2566_1_14

@[reducible] noncomputable def ec53021_2566_1_30 :
    Nat :=
  ec53021_2566_1_22 (nat_lit 1)

@[reducible] noncomputable def ec53021_2566_1_31 :
    Nat :=
  ec53021_2566_1_28 (nat_lit 1)

@[reducible] noncomputable def ec53021_2566_1_32 :
    Nat :=
  ec53021_2566_1_23 (nat_lit 1)

@[reducible] noncomputable def ec53021_2566_1_33 :
    Nat :=
  ec53021_2566_1_28 ec53021_2566_1_4

@[reducible] noncomputable def ec53021_2566_1_34 :
    Nat :=
  ec53021_2566_1_25 ec53021_2566_1_0

@[reducible] noncomputable def ec53021_2566_1_36 :
    Nat :=
  Nat.mul (nat_lit 10000000000) ec53021_2566_1_32

@[reducible] noncomputable def ec53021_2566_1_37 :
    Nat :=
  Nat.add (nat_lit 0) ec53021_2566_1_31

@[reducible] noncomputable def ec53021_2566_1_38 :
    Nat :=
  ec53021_2566_1_22 ec53021_2566_1_0

@[reducible] noncomputable def ec53021_2566_1_39 :
    Nat :=
  Nat.add (nat_lit 0) ec53021_2566_1_38

@[reducible] noncomputable def ec53021_2566_1_40 :
    Nat :=
  Nat.mul (nat_lit 1000) ec53021_2566_1_34

@[reducible] noncomputable def ec53021_2566_1_44 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9999999999)) ec53021_2566_1_37

theorem ec53021_2566_1_47 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_2566_1_7 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec53021_2566_1_7 P) ec53021_2566_1_19)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec53021_2566_1_7 P) ec53021_2566_1_19)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53021_2566_1_19 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53021_2566_1_7 P)))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_2566_1_7 P) → @LE.le.{0} Real Real.instLE (ec53021_2566_1_7 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec53021_2566_1_7 P) ec53021_2566_1_19) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec53021_2566_1_20 P ec53021_2566_1_19 (@Eq.refl.{1} Bool Bool.true)).2

@[reducible] noncomputable def ec53021_2566_1_48 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 999)) ec53021_2566_1_39

@[reducible] noncomputable def ec53021_2566_1_53 :
    Nat :=
  Nat.add ec53021_2566_1_40 ec53021_2566_1_30

@[reducible] noncomputable def ec53021_2566_1_56 :
    Nat :=
  Nat.add ec53021_2566_1_36 ec53021_2566_1_33

theorem ec53021_2566_1_96 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) ec53021_2566_1_54 (ec53021_2566_1_57 P)) (ec53021_2566_1_57 P) Bool.false (nat_lit 1000) (nat_lit 1) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec53021_2566_1_54 (ec53021_2566_1_57 P) Bool.false (nat_lit 1000) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 1000))

theorem ec53021_2566_1_119 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec53021_2566_1_14 ec53021_2566_1_107 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec53021_2566_1_14 ec53021_2566_1_107) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_2566_1_14 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 40000000004) ec53021_2566_1_14 ec53021_2566_1_107

theorem ec53021_2566_1_120 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec53021_2566_1_14 ec53021_2566_1_107 ec53021_2566_1_14 ec53021_2566_1_107 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 40000000004) ec53021_2566_1_14 ec53021_2566_1_107

theorem ec53021_2566_1_122 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec53021_2566_1_14 ec53021_2566_1_107 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec53021_2566_1_14 ec53021_2566_1_107) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_2566_1_14 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 40000000004) ec53021_2566_1_14 ec53021_2566_1_107

theorem ec53021_2566_1_130 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4004) ec53021_2566_1_16 (ec53021_2566_1_126 P) ec53021_2566_1_16 (ec53021_2566_1_126 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4004) ec53021_2566_1_16 (ec53021_2566_1_126 P)

theorem ec53021_2566_1_133 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4004) ec53021_2566_1_16 (ec53021_2566_1_126 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4004) ec53021_2566_1_16 (ec53021_2566_1_126 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_2566_1_16 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4004) ec53021_2566_1_16 (ec53021_2566_1_126 P)

theorem ec53021_2566_1_135 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4004) ec53021_2566_1_16 (ec53021_2566_1_126 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4004) ec53021_2566_1_16 (ec53021_2566_1_126 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_2566_1_16 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4004) ec53021_2566_1_16 (ec53021_2566_1_126 P)

theorem ec53021_2566_1_165 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec53021_2566_1_14 ec53021_2566_1_107 ec53021_2566_1_4 ec53021_2566_1_41 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 40000000004) ec53021_2566_1_14 ec53021_2566_1_107 ec53021_2566_1_4 ec53021_2566_1_79 ec53021_2566_1_41 ec53021_2566_1_120

theorem ec53021_2566_1_172 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4004) ec53021_2566_1_16 (ec53021_2566_1_126 P) ec53021_2566_1_0 (ec53021_2566_1_105 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4004) ec53021_2566_1_16 (ec53021_2566_1_126 P) ec53021_2566_1_0 (ec53021_2566_1_57 P) (ec53021_2566_1_105 P) (ec53021_2566_1_130 P)

theorem ec53021_2566_1_184 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12325424) ec53021_2566_1_67 (ec53021_2566_1_182 P) ec53021_2566_1_67 (ec53021_2566_1_182 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12325424) ec53021_2566_1_67 (ec53021_2566_1_182 P)

theorem ec53021_2566_1_185 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12325424) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12325424) ec53021_2566_1_67 (ec53021_2566_1_182 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12325424) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12325424) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12325424) ec53021_2566_1_67 (ec53021_2566_1_182 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12325424) ec53021_2566_1_67 (ec53021_2566_1_182 P)

theorem ec53021_2566_1_186 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12325424) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12325424) ec53021_2566_1_67 (ec53021_2566_1_182 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12325424) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12325424) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12325424) ec53021_2566_1_67 (ec53021_2566_1_182 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_2566_1_67 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12325424) ec53021_2566_1_67 (ec53021_2566_1_182 P)

theorem ec53021_2566_1_187 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12325424) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12325424) ec53021_2566_1_67 (ec53021_2566_1_182 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12325424) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12325424) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12325424) ec53021_2566_1_67 (ec53021_2566_1_182 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_2566_1_67 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12325424) ec53021_2566_1_67 (ec53021_2566_1_182 P)

theorem ec53021_2566_1_188 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2566_1_183 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2566_1_183 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2566_1_183 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec53021_2566_1_183 P)

theorem ec53021_2566_1_189 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2566_1_183 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2566_1_183 P) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2566_1_183 P) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec53021_2566_1_183 P)

theorem ec53021_2566_1_190 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2566_1_183 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2566_1_183 P) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2566_1_183 P) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec53021_2566_1_183 P)

theorem ec53021_2566_1_191 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2566_1_183 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2566_1_183 P) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53021_2566_1_183 P)

theorem ec53021_2566_1_192 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2566_1_183 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2566_1_183 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53021_2566_1_183 P)

theorem ec53021_2566_1_193 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2566_1_183 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2566_1_183 P) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2566_1_183 P) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53021_2566_1_183 P)

theorem ec53021_2566_1_194 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2566_1_183 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2566_1_183 P) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2566_1_183 P) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec53021_2566_1_183 P)

theorem ec53021_2566_1_195 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2566_1_183 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2566_1_183 P) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2566_1_183 P) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53021_2566_1_183 P)

theorem ec53021_2566_1_196 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2566_1_183 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2566_1_183 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec53021_2566_1_183 P)

theorem ec53021_2566_1_202 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12325424) ec53021_2566_1_67 (ec53021_2566_1_182 P) ec53021_2566_1_65 (ec53021_2566_1_180 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2566_1_185 P ec53021_2566_1_65 ec53021_2566_1_9 (ec53021_2566_1_180 P) (ec53021_2566_1_184 P)

theorem ec53021_2566_1_203 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12325424) ec53021_2566_1_67 (ec53021_2566_1_182 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53021_2566_1_9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_2566_1_67 ec53021_2566_1_65) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2566_1_187 P ec53021_2566_1_65 ec53021_2566_1_9 (ec53021_2566_1_180 P) (ec53021_2566_1_184 P)

theorem ec53021_2566_1_204 :
    @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53021_2566_1_79 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 40000000004) ec53021_2566_1_14 ec53021_2566_1_107 (Nat.add ec53021_2566_1_44 ec53021_2566_1_56) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53021_2566_1_79 (nat_lit 0) (ec53021_2566_1_23 ec53021_2566_1_4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec53021_2566_1_118) (ec53021_2566_1_122 ec53021_2566_1_4 ec53021_2566_1_79 ec53021_2566_1_41 ec53021_2566_1_120) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec53021_2566_1_118 ec53021_2566_1_44 ec53021_2566_1_56 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec53021_2566_1_118 ec53021_2566_1_37 Bool.true (nat_lit 9999999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec53021_2566_1_118 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53021_2566_1_26 (nat_lit 0) ec53021_2566_1_31 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec53021_2566_1_118) (ec53021_2566_1_119 (nat_lit 1) ec53021_2566_1_26 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec53021_2566_1_165) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec53021_2566_1_118 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000000000) ec53021_2566_1_26) ec53021_2566_1_79 ec53021_2566_1_36 ec53021_2566_1_33 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec53021_2566_1_118 ec53021_2566_1_26 ec53021_2566_1_32 (nat_lit 10000000000) (ec53021_2566_1_122 (nat_lit 1) ec53021_2566_1_26 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec53021_2566_1_165)) (ec53021_2566_1_119 ec53021_2566_1_4 ec53021_2566_1_79 ec53021_2566_1_41 ec53021_2566_1_120) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec53021_2566_1_79 ec53021_2566_1_26 Bool.false (nat_lit 10000000000) (nat_lit 0) ec53021_2566_1_66)))

theorem ec53021_2566_1_205 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec53021_2566_1_7 P) ec53021_2566_1_19) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec53021_2566_1_47 P).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53021_2566_1_79 (ec53021_2566_1_7 P) ec53021_2566_1_204 (ec53021_2566_1_5 P))

theorem ec53021_2566_1_206 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12325424) ec53021_2566_1_67 (ec53021_2566_1_182 P) ec53021_2566_1_64 (ec53021_2566_1_179 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2566_1_185 P ec53021_2566_1_64 ec53021_2566_1_8 (ec53021_2566_1_179 P) (ec53021_2566_1_202 P)

theorem ec53021_2566_1_207 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12325424) ec53021_2566_1_67 (ec53021_2566_1_182 P) ec53021_2566_1_63 (ec53021_2566_1_178 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2566_1_185 P ec53021_2566_1_63 ec53021_2566_1_13 (ec53021_2566_1_178 P) (ec53021_2566_1_206 P)

theorem ec53021_2566_1_208 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12325424) ec53021_2566_1_67 (ec53021_2566_1_182 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53021_2566_1_11) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_2566_1_67 ec53021_2566_1_60) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2566_1_187 P ec53021_2566_1_60 ec53021_2566_1_11 (ec53021_2566_1_176 P) (ec53021_2566_1_207 P)

theorem ec53021_2566_1_209 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12325424) ec53021_2566_1_67 (ec53021_2566_1_182 P) ec53021_2566_1_60 (ec53021_2566_1_176 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2566_1_185 P ec53021_2566_1_60 ec53021_2566_1_11 (ec53021_2566_1_176 P) (ec53021_2566_1_207 P)

theorem ec53021_2566_1_210 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12325424) ec53021_2566_1_67 (ec53021_2566_1_182 P) ec53021_2566_1_52 (ec53021_2566_1_174 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2566_1_185 P ec53021_2566_1_52 ec53021_2566_1_12 (ec53021_2566_1_174 P) (ec53021_2566_1_209 P)

theorem ec53021_2566_1_211 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12325424) ec53021_2566_1_67 (ec53021_2566_1_182 P) ec53021_2566_1_51 (ec53021_2566_1_173 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2566_1_185 P ec53021_2566_1_51 ec53021_2566_1_10 (ec53021_2566_1_173 P) (ec53021_2566_1_210 P)

theorem ec53021_2566_1_212 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12325424) ec53021_2566_1_67 (ec53021_2566_1_182 P) ec53021_2566_1_50 (ec53021_2566_1_170 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2566_1_185 P ec53021_2566_1_50 (ec53021_2566_1_101 P) (ec53021_2566_1_170 P) (ec53021_2566_1_211 P)

theorem ec53021_2566_1_213 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12325424) ec53021_2566_1_67 (ec53021_2566_1_182 P) ec53021_2566_1_46 (ec53021_2566_1_164 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2566_1_185 P ec53021_2566_1_46 ec53021_2566_1_84 (ec53021_2566_1_164 P) (ec53021_2566_1_212 P)

theorem ec53021_2566_1_214 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12325424) ec53021_2566_1_67 (ec53021_2566_1_182 P)) (ec53021_2566_1_21 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_2566_1_67 ec53021_2566_1_43) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2566_1_186 P ec53021_2566_1_43 (ec53021_2566_1_21 P) (ec53021_2566_1_158 P) (ec53021_2566_1_213 P)

theorem ec53021_2566_1_215 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12325424) ec53021_2566_1_67 (ec53021_2566_1_182 P) ec53021_2566_1_43 (ec53021_2566_1_158 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2566_1_185 P ec53021_2566_1_43 (ec53021_2566_1_21 P) (ec53021_2566_1_158 P) (ec53021_2566_1_213 P)

theorem ec53021_2566_1_216 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12325424) ec53021_2566_1_67 (ec53021_2566_1_182 P) ec53021_2566_1_35 (ec53021_2566_1_152 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2566_1_185 P ec53021_2566_1_35 (ec53021_2566_1_62 P) (ec53021_2566_1_152 P) (ec53021_2566_1_215 P)

theorem ec53021_2566_1_217 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12325424) ec53021_2566_1_67 (ec53021_2566_1_182 P) ec53021_2566_1_29 (ec53021_2566_1_131 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2566_1_185 P ec53021_2566_1_29 (ec53021_2566_1_61 P) (ec53021_2566_1_131 P) (ec53021_2566_1_216 P)

theorem ec53021_2566_1_218 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12325424) ec53021_2566_1_67 (ec53021_2566_1_182 P) ec53021_2566_1_15 ec53021_2566_1_83 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2566_1_185 P ec53021_2566_1_15 (ec53021_2566_1_85 P) ec53021_2566_1_83 (ec53021_2566_1_217 P)

theorem ec53021_2566_1_219 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12325424) ec53021_2566_1_67 (ec53021_2566_1_182 P) ec53021_2566_1_6 ec53021_2566_1_42 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2566_1_185 P ec53021_2566_1_6 ec53021_2566_1_59 ec53021_2566_1_42 (ec53021_2566_1_218 P)

theorem ec53021_2566_1_220 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12325424) ec53021_2566_1_67 (ec53021_2566_1_182 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53021_2566_1_59) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_2566_1_67 ec53021_2566_1_6) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2566_1_187 P ec53021_2566_1_6 ec53021_2566_1_59 ec53021_2566_1_42 (ec53021_2566_1_218 P)

theorem ec53021_2566_1_221 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12325424) ec53021_2566_1_67 (ec53021_2566_1_182 P)) ec53021_2566_1_59 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_2566_1_67 ec53021_2566_1_6) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2566_1_186 P ec53021_2566_1_6 ec53021_2566_1_59 ec53021_2566_1_42 (ec53021_2566_1_218 P)

theorem ec53021_2566_1_223 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12325424) ec53021_2566_1_67 (ec53021_2566_1_182 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53021_2566_1_26) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_2566_1_67 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2566_1_187 P (nat_lit 1) ec53021_2566_1_26 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12325424)) (ec53021_2566_1_219 P)

theorem ec53021_2566_1_224 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12325424) ec53021_2566_1_67 (ec53021_2566_1_182 P)) ec53021_2566_1_26 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_2566_1_67 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2566_1_186 P (nat_lit 1) ec53021_2566_1_26 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12325424)) (ec53021_2566_1_219 P)

variable {P} (r : Plan P)

namespace Plan

theorem ec53021_2689_1_365 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), Not (@LE.le.{0} Real Real.instLE (ec53021_2689_1_2 P r) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (ec53021_2689_1_362 P r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (h : Not (@LE.le.{0} Real Real.instLE (ec53021_2689_1_2 P r) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec53021_2689_1_362 P r) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) h

theorem ec53021_2924_1_2 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @LE.le.{0} Real Real.instLE (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)) (@OfNat.ofNat.{0} Nat (nat_lit 214) (instOfNatNat (nat_lit 214)))) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.hub P r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.hub_lo P r

theorem ec53021_2924_1_18 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (n : Nat), @Even.{0} Nat instAddNat n → And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec53021_2924_1_13 P) n)) (@LT.lt.{0} Real Real.instLT (ec53021_2924_1_13 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec53021_2924_1_13 P) n)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules (ec53021_2924_1_13 P)

theorem ec53021_2924_1_31 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (n : Nat), @Eq.{1} Bool (Nat.ble (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_2924_1_13 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec53021_2924_1_13 P) n)) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_2924_1_13 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec53021_2924_1_13 P) n)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec53021_2924_1_13 P) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53021_2924_1_13 P)))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_2924_1_13 P) → @LE.le.{0} Real Real.instLE (ec53021_2924_1_13 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec53021_2924_1_13 P) n) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.true (ec53021_2924_1_13 P)

@[reducible] noncomputable def ec53021_2924_1_35 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_2924_1_27

@[reducible] noncomputable def ec53021_2924_1_36 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_2924_1_27

@[reducible] noncomputable def ec53021_2924_1_37 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_2924_1_32

@[reducible] noncomputable def ec53021_2924_1_38 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_2924_1_32

@[reducible] noncomputable def ec53021_2924_1_42 :
    Nat :=
  ec53021_2924_1_35 (nat_lit 1)

theorem ec53021_2924_1_43 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (n : Nat), @Eq.{1} Bool (Nat.ble (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_2924_1_21 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec53021_2924_1_21 P) n)) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_2924_1_21 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec53021_2924_1_21 P) n)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec53021_2924_1_21 P) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53021_2924_1_21 P)))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_2924_1_21 P) → @LE.le.{0} Real Real.instLE (ec53021_2924_1_21 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec53021_2924_1_21 P) n) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.true (ec53021_2924_1_21 P)

@[reducible] noncomputable def ec53021_2924_1_44 :
    Nat :=
  ec53021_2924_1_38 (nat_lit 1)

@[reducible] noncomputable def ec53021_2924_1_49 :
    Nat :=
  ec53021_2924_1_37 (nat_lit 1)

@[reducible] noncomputable def ec53021_2924_1_51 :
    Nat :=
  Nat.add (nat_lit 0) ec53021_2924_1_49

@[reducible] noncomputable def ec53021_2924_1_53 :
    Nat :=
  Nat.mul (nat_lit 1000000) ec53021_2924_1_44

@[reducible] noncomputable def ec53021_2924_1_54 :
    Nat :=
  ec53021_2924_1_36 ec53021_2924_1_8

@[reducible] noncomputable def ec53021_2924_1_56 :
    Nat :=
  ec53021_2924_1_37 ec53021_2924_1_4

@[reducible] noncomputable def ec53021_2924_1_57 :
    Nat :=
  ec53021_2924_1_35 ec53021_2924_1_8

@[reducible] noncomputable def ec53021_2924_1_61 :
    Nat :=
  Nat.add (nat_lit 0) ec53021_2924_1_57

@[reducible] noncomputable def ec53021_2924_1_65 :
    Nat :=
  Nat.mul (nat_lit 4) ec53021_2924_1_54

@[reducible] noncomputable def ec53021_2924_1_67 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 999999)) ec53021_2924_1_51

theorem ec53021_2924_1_72 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_2924_1_13 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec53021_2924_1_13 P) ec53021_2924_1_23)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec53021_2924_1_13 P) ec53021_2924_1_23)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53021_2924_1_23 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53021_2924_1_13 P)))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_2924_1_13 P) → @LE.le.{0} Real Real.instLE (ec53021_2924_1_13 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec53021_2924_1_13 P) ec53021_2924_1_23) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec53021_2924_1_31 P ec53021_2924_1_23 (@Eq.refl.{1} Bool Bool.true)).2

theorem ec53021_2924_1_73 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_2924_1_13 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec53021_2924_1_13 P) ec53021_2924_1_26)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec53021_2924_1_13 P) ec53021_2924_1_26)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53021_2924_1_26 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53021_2924_1_13 P)))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_2924_1_13 P) → @LE.le.{0} Real Real.instLE (ec53021_2924_1_13 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec53021_2924_1_13 P) ec53021_2924_1_26) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec53021_2924_1_31 P ec53021_2924_1_26 (@Eq.refl.{1} Bool Bool.true)).2

theorem ec53021_2924_1_74 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_2924_1_13 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec53021_2924_1_13 P) ec53021_2924_1_20)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec53021_2924_1_13 P) ec53021_2924_1_20)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53021_2924_1_20 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53021_2924_1_13 P)))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_2924_1_13 P) → @LE.le.{0} Real Real.instLE (ec53021_2924_1_13 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec53021_2924_1_13 P) ec53021_2924_1_20) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec53021_2924_1_31 P ec53021_2924_1_20 (@Eq.refl.{1} Bool Bool.true)).2

@[reducible] noncomputable def ec53021_2924_1_75 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 3)) ec53021_2924_1_61

theorem ec53021_2924_1_76 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec53021_2924_1_13 P) ec53021_2924_1_20)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53021_2924_1_20 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53021_2924_1_13 P))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec53021_2924_1_74 P).2.1

theorem ec53021_2924_1_77 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_2924_1_21 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec53021_2924_1_21 P) ec53021_2924_1_29)) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_2924_1_21 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec53021_2924_1_21 P) ec53021_2924_1_29)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec53021_2924_1_21 P) ec53021_2924_1_29)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53021_2924_1_29 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53021_2924_1_21 P)))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_2924_1_21 P) → @LE.le.{0} Real Real.instLE (ec53021_2924_1_21 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec53021_2924_1_21 P) ec53021_2924_1_29) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2924_1_43 P ec53021_2924_1_29 (@Eq.refl.{1} Bool Bool.true)

theorem ec53021_2924_1_81 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_2924_1_21 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec53021_2924_1_21 P) ec53021_2924_1_29)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec53021_2924_1_21 P) ec53021_2924_1_29)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53021_2924_1_29 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53021_2924_1_21 P)))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_2924_1_21 P) → @LE.le.{0} Real Real.instLE (ec53021_2924_1_21 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec53021_2924_1_21 P) ec53021_2924_1_29) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec53021_2924_1_77 P).2

@[reducible] noncomputable def ec53021_2924_1_85 :
    Nat :=
  Nat.add ec53021_2924_1_53 ec53021_2924_1_56

@[reducible] noncomputable def ec53021_2924_1_88 :
    Nat :=
  Nat.add ec53021_2924_1_65 ec53021_2924_1_42

@[reducible] noncomputable def ec53021_2924_1_114 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_2924_1_113

@[reducible] noncomputable def ec53021_2924_1_115 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_2924_1_113

@[reducible] noncomputable def ec53021_2924_1_116 :
    Nat :=
  ec53021_2924_1_115 (nat_lit 1)

theorem ec53021_2924_1_117 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast ec53021_2924_1_103) (@Nat.cast.{0} Real Real.instNatCast (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe ec53021_2924_1_103 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s_lo P)

@[reducible] noncomputable def ec53021_2924_1_119 :
    Nat :=
  ec53021_2924_1_114 (nat_lit 1)

@[reducible] noncomputable def ec53021_2924_1_121 :
    Nat :=
  ec53021_2924_1_115 ec53021_2924_1_9

@[reducible] noncomputable def ec53021_2924_1_122 :
    Nat :=
  Nat.add (nat_lit 0) ec53021_2924_1_119

@[reducible] noncomputable def ec53021_2924_1_124 :
    Nat :=
  ec53021_2924_1_114 ec53021_2924_1_9

@[reducible] noncomputable def ec53021_2924_1_125 :
    Nat :=
  ec53021_2924_1_115 ec53021_2924_1_30

@[reducible] noncomputable def ec53021_2924_1_126 :
    Nat :=
  ec53021_2924_1_114 ec53021_2924_1_30

@[reducible] noncomputable def ec53021_2924_1_129 :
    Nat :=
  ec53021_2924_1_10 ec53021_2924_1_122

@[reducible] noncomputable def ec53021_2924_1_133 :
    Nat :=
  ec53021_2924_1_114 ec53021_2924_1_48

@[reducible] noncomputable def ec53021_2924_1_134 :
    Nat :=
  ec53021_2924_1_115 ec53021_2924_1_48

@[reducible] noncomputable def ec53021_2924_1_135 :
    Nat :=
  ec53021_2924_1_115 ec53021_2924_1_52

@[reducible] noncomputable def ec53021_2924_1_136 :
    Nat :=
  ec53021_2924_1_114 ec53021_2924_1_52

@[reducible] noncomputable def ec53021_2924_1_137 :
    Nat :=
  Nat.mul (nat_lit 6) ec53021_2924_1_134

@[reducible] noncomputable def ec53021_2924_1_139 :
    Nat :=
  ec53021_2924_1_115 ec53021_2924_1_59

@[reducible] noncomputable def ec53021_2924_1_140 :
    Nat :=
  Nat.mul (nat_lit 594) ec53021_2924_1_135

@[reducible] noncomputable def ec53021_2924_1_141 :
    Nat :=
  ec53021_2924_1_114 ec53021_2924_1_59

@[reducible] noncomputable def ec53021_2924_1_143 :
    Nat :=
  ec53021_2924_1_114 ec53021_2924_1_70

@[reducible] noncomputable def ec53021_2924_1_144 :
    Nat :=
  ec53021_2924_1_115 ec53021_2924_1_70

@[reducible] noncomputable def ec53021_2924_1_146 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_2924_1_145

@[reducible] noncomputable def ec53021_2924_1_147 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_2924_1_145

@[reducible] noncomputable def ec53021_2924_1_148 :
    Nat :=
  Nat.mul (nat_lit 256) ec53021_2924_1_143

@[reducible] noncomputable def ec53021_2924_1_149 :
    Nat :=
  ec53021_2924_1_114 ec53021_2924_1_79

@[reducible] noncomputable def ec53021_2924_1_151 :
    Nat :=
  Nat.mul (nat_lit 6) ec53021_2924_1_144

@[reducible] noncomputable def ec53021_2924_1_152 :
    Nat :=
  ec53021_2924_1_147 (nat_lit 1)

@[reducible] noncomputable def ec53021_2924_1_153 :
    Nat :=
  ec53021_2924_1_115 ec53021_2924_1_79

@[reducible] noncomputable def ec53021_2924_1_154 :
    Nat :=
  ec53021_2924_1_146 (nat_lit 1)

theorem ec53021_2924_1_155 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_2924_1_94 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_2924_1_91 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_2924_1_94 P) (ec53021_2924_1_91 P))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_2924_1_94 P) → @LT.lt.{0} Real Real.instLT (ec53021_2924_1_91 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_2924_1_94 P) (ec53021_2924_1_91 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec53021_2924_1_94 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_2924_1_91 P) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_2924_1_94 P) (ec53021_2924_1_91 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec53021_2924_1_94 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (ec53021_2924_1_91 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_2924_1_94 P) (ec53021_2924_1_91 P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_2924_1_94 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_2924_1_91 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_2924_1_94 P) (ec53021_2924_1_91 P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_2924_1_94 P) → @LE.le.{0} Real Real.instLE (ec53021_2924_1_91 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_2924_1_94 P) (ec53021_2924_1_91 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec53021_2924_1_94 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_2924_1_91 P) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_2924_1_94 P) (ec53021_2924_1_91 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec53021_2924_1_94 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec53021_2924_1_91 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_2924_1_94 P) (ec53021_2924_1_91 P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_2924_1_94 P) → @LE.le.{0} Real Real.instLE (ec53021_2924_1_94 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_2924_1_94 P) (ec53021_2924_1_91 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_2924_1_91 P) → @LE.le.{0} Real Real.instLE (ec53021_2924_1_91 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_2924_1_94 P) (ec53021_2924_1_91 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_2924_1_94 P) (ec53021_2924_1_91 P)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_2924_1_94 P) (ec53021_2924_1_91 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53021_2924_1_94 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53021_2924_1_91 P)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_2924_1_94 P) (ec53021_2924_1_91 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_2924_1_94 P) (ec53021_2924_1_91 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53021_2924_1_94 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53021_2924_1_91 P)))))))))))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec53021_2924_1_94 P) (ec53021_2924_1_91 P)

@[reducible] noncomputable def ec53021_2924_1_156 :
    Nat :=
  ec53021_2924_1_115 ec53021_2924_1_82

@[reducible] noncomputable def ec53021_2924_1_157 :
    Nat :=
  ec53021_2924_1_114 ec53021_2924_1_82

@[reducible] noncomputable def ec53021_2924_1_158 :
    Nat :=
  Nat.add (nat_lit 0) ec53021_2924_1_152

@[reducible] noncomputable def ec53021_2924_1_159 :
    Nat :=
  ec53021_2924_1_146 ec53021_2924_1_3

@[reducible] noncomputable def ec53021_2924_1_160 :
    Nat :=
  ec53021_2924_1_147 ec53021_2924_1_3

theorem ec53021_2924_1_161 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_2924_1_94 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_2924_1_91 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_2924_1_94 P) (ec53021_2924_1_91 P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_2924_1_94 P) → @LE.le.{0} Real Real.instLE (ec53021_2924_1_91 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_2924_1_94 P) (ec53021_2924_1_91 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec53021_2924_1_94 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_2924_1_91 P) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_2924_1_94 P) (ec53021_2924_1_91 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec53021_2924_1_94 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec53021_2924_1_91 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_2924_1_94 P) (ec53021_2924_1_91 P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_2924_1_94 P) → @LE.le.{0} Real Real.instLE (ec53021_2924_1_94 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_2924_1_94 P) (ec53021_2924_1_91 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_2924_1_91 P) → @LE.le.{0} Real Real.instLE (ec53021_2924_1_91 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_2924_1_94 P) (ec53021_2924_1_91 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_2924_1_94 P) (ec53021_2924_1_91 P)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_2924_1_94 P) (ec53021_2924_1_91 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53021_2924_1_94 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53021_2924_1_91 P)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_2924_1_94 P) (ec53021_2924_1_91 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_2924_1_94 P) (ec53021_2924_1_91 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53021_2924_1_94 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53021_2924_1_91 P)))))))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec53021_2924_1_155 P).2.2.2.2

@[reducible] noncomputable def ec53021_2924_1_162 :
    Nat :=
  ec53021_2924_1_147 ec53021_2924_1_28

@[reducible] noncomputable def ec53021_2924_1_164 :
    Nat :=
  Nat.mul (nat_lit 214) ec53021_2924_1_156

@[reducible] noncomputable def ec53021_2924_1_165 :
    Nat :=
  ec53021_2924_1_146 ec53021_2924_1_28

@[reducible] noncomputable def ec53021_2924_1_166 :
    Nat :=
  ec53021_2924_1_114 ec53021_2924_1_90

@[reducible] noncomputable def ec53021_2924_1_167 :
    Nat :=
  ec53021_2924_1_115 ec53021_2924_1_90

@[reducible] noncomputable def ec53021_2924_1_168 :
    Nat :=
  ec53021_2924_1_0 ec53021_2924_1_158

theorem ec53021_2924_1_171 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) ec53021_2924_1_87 (ec53021_2924_1_104 P)) (ec53021_2924_1_104 P) Bool.false (nat_lit 4) (nat_lit 1) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec53021_2924_1_87 (ec53021_2924_1_104 P) Bool.false (nat_lit 4) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 4))

@[reducible] noncomputable def ec53021_2924_1_172 :
    Nat :=
  ec53021_2924_1_147 ec53021_2924_1_46

@[reducible] noncomputable def ec53021_2924_1_173 :
    Nat :=
  ec53021_2924_1_114 ec53021_2924_1_95

@[reducible] noncomputable def ec53021_2924_1_174 :
    Nat :=
  ec53021_2924_1_115 ec53021_2924_1_95

@[reducible] noncomputable def ec53021_2924_1_175 :
    Nat :=
  ec53021_2924_1_146 ec53021_2924_1_46

theorem ec53021_2924_1_177 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec53021_2924_1_32 ec53021_2924_1_150 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec53021_2924_1_32 ec53021_2924_1_150) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_2924_1_32 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4000004) ec53021_2924_1_32 ec53021_2924_1_150

theorem ec53021_2924_1_179 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec53021_2924_1_32 ec53021_2924_1_150 ec53021_2924_1_32 ec53021_2924_1_150 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4000004) ec53021_2924_1_32 ec53021_2924_1_150

theorem ec53021_2924_1_180 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec53021_2924_1_32 ec53021_2924_1_150 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec53021_2924_1_32 ec53021_2924_1_150) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_2924_1_32 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4000004) ec53021_2924_1_32 ec53021_2924_1_150

@[reducible] noncomputable def ec53021_2924_1_182 :
    Nat :=
  ec53021_2924_1_146 ec53021_2924_1_55

@[reducible] noncomputable def ec53021_2924_1_183 :
    Nat :=
  ec53021_2924_1_147 ec53021_2924_1_55

@[reducible] noncomputable def ec53021_2924_1_185 :
    Nat :=
  Nat.mul (nat_lit 594) ec53021_2924_1_175

@[reducible] noncomputable def ec53021_2924_1_186 :
    Nat :=
  ec53021_2924_1_114 ec53021_2924_1_108

@[reducible] noncomputable def ec53021_2924_1_187 :
    Nat :=
  ec53021_2924_1_115 ec53021_2924_1_108

@[reducible] noncomputable def ec53021_2924_1_188 :
    Nat :=
  Nat.mul (nat_lit 4) ec53021_2924_1_173

@[reducible] noncomputable def ec53021_2924_1_190 :
    Nat :=
  Nat.mul (nat_lit 256) ec53021_2924_1_183

@[reducible] noncomputable def ec53021_2924_1_191 :
    Nat :=
  ec53021_2924_1_147 ec53021_2924_1_63

@[reducible] noncomputable def ec53021_2924_1_192 :
    Nat :=
  ec53021_2924_1_146 ec53021_2924_1_63

@[reducible] noncomputable def ec53021_2924_1_193 :
    Nat :=
  Nat.mul (nat_lit 6) ec53021_2924_1_182

@[reducible] noncomputable def ec53021_2924_1_195 :
    Nat :=
  ec53021_2924_1_146 ec53021_2924_1_71

@[reducible] noncomputable def ec53021_2924_1_197 :
    Nat :=
  ec53021_2924_1_147 ec53021_2924_1_71

@[reducible] noncomputable def ec53021_2924_1_198 :
    Nat :=
  Nat.mul (nat_lit 20) ec53021_2924_1_195

@[reducible] noncomputable def ec53021_2924_1_199 :
    Nat :=
  Nat.mul (nat_lit 200) ec53021_2924_1_195

@[reducible] noncomputable def ec53021_2924_1_200 :
    Nat :=
  Nat.mul (nat_lit 214) ec53021_2924_1_197

@[reducible] noncomputable def ec53021_2924_1_201 :
    Nat :=
  ec53021_2924_1_146 ec53021_2924_1_80

@[reducible] noncomputable def ec53021_2924_1_202 :
    Nat :=
  ec53021_2924_1_147 ec53021_2924_1_80

theorem ec53021_2924_1_203 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_2924_1_178 P) → @LE.le.{0} Real Real.instLE (ec53021_2924_1_12 P r) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_2924_1_178 P) (ec53021_2924_1_12 P r)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec53021_2924_1_178 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_2924_1_12 P r) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_2924_1_178 P) (ec53021_2924_1_12 P r)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec53021_2924_1_178 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec53021_2924_1_12 P r) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_2924_1_178 P) (ec53021_2924_1_12 P r))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_2924_1_178 P) → @LE.le.{0} Real Real.instLE (ec53021_2924_1_178 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_2924_1_178 P) (ec53021_2924_1_12 P r)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_2924_1_12 P r) → @LE.le.{0} Real Real.instLE (ec53021_2924_1_12 P r) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_2924_1_178 P) (ec53021_2924_1_12 P r)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_2924_1_178 P) (ec53021_2924_1_12 P r)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_2924_1_178 P) (ec53021_2924_1_12 P r))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53021_2924_1_178 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53021_2924_1_12 P r)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_2924_1_178 P) (ec53021_2924_1_12 P r)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_2924_1_178 P) (ec53021_2924_1_12 P r))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53021_2924_1_178 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53021_2924_1_12 P r))))))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec53021_2924_1_178 P) (ec53021_2924_1_12 P r)).2.2.2.2.2

@[reducible] noncomputable def ec53021_2924_1_204 :
    Nat :=
  ec53021_2924_1_146 ec53021_2924_1_83

@[reducible] noncomputable def ec53021_2924_1_205 :
    Nat :=
  ec53021_2924_1_147 ec53021_2924_1_83

@[reducible] noncomputable def ec53021_2924_1_207 :
    Nat :=
  ec53021_2924_1_146 ec53021_2924_1_89

@[reducible] noncomputable def ec53021_2924_1_208 :
    Nat :=
  ec53021_2924_1_147 ec53021_2924_1_89

@[reducible] noncomputable def ec53021_2924_1_210 :
    Nat :=
  ec53021_2924_1_146 ec53021_2924_1_96

@[reducible] noncomputable def ec53021_2924_1_211 :
    Nat :=
  ec53021_2924_1_147 ec53021_2924_1_96

@[reducible] noncomputable def ec53021_2924_1_213 :
    Nat :=
  ec53021_2924_1_147 ec53021_2924_1_105

@[reducible] noncomputable def ec53021_2924_1_214 :
    Nat :=
  ec53021_2924_1_146 ec53021_2924_1_105

@[reducible] noncomputable def ec53021_2924_1_215 :
    Nat :=
  Nat.add ec53021_2924_1_116 ec53021_2924_1_136

@[reducible] noncomputable def ec53021_2924_1_216 :
    Nat :=
  ec53021_2924_1_147 ec53021_2924_1_112

@[reducible] noncomputable def ec53021_2924_1_217 :
    Nat :=
  ec53021_2924_1_146 ec53021_2924_1_112

@[reducible] noncomputable def ec53021_2924_1_218 :
    Nat :=
  ec53021_2924_1_10 ec53021_2924_1_215

@[reducible] noncomputable def ec53021_2924_1_219 :
    Nat :=
  ec53021_2924_1_147 ec53021_2924_1_118

@[reducible] noncomputable def ec53021_2924_1_220 :
    Nat :=
  ec53021_2924_1_146 ec53021_2924_1_118

@[reducible] noncomputable def ec53021_2924_1_221 :
    Nat :=
  ec53021_2924_1_146 ec53021_2924_1_123

@[reducible] noncomputable def ec53021_2924_1_222 :
    Nat :=
  ec53021_2924_1_147 ec53021_2924_1_123

@[reducible] noncomputable def ec53021_2924_1_223 :
    Nat :=
  Nat.add ec53021_2924_1_135 ec53021_2924_1_133

@[reducible] noncomputable def ec53021_2924_1_224 :
    Nat :=
  ec53021_2924_1_147 ec53021_2924_1_127

@[reducible] noncomputable def ec53021_2924_1_225 :
    Nat :=
  ec53021_2924_1_146 ec53021_2924_1_127

@[reducible] noncomputable def ec53021_2924_1_226 :
    Nat :=
  Nat.add ec53021_2924_1_153 ec53021_2924_1_124

@[reducible] noncomputable def ec53021_2924_1_227 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 80639)) ec53021_2924_1_223

@[reducible] noncomputable def ec53021_2924_1_228 :
    Nat :=
  ec53021_2924_1_146 ec53021_2924_1_132

@[reducible] noncomputable def ec53021_2924_1_229 :
    Nat :=
  Nat.mul (nat_lit 3) ec53021_2924_1_224

@[reducible] noncomputable def ec53021_2924_1_230 :
    Nat :=
  Nat.add ec53021_2924_1_137 ec53021_2924_1_139

@[reducible] noncomputable def ec53021_2924_1_231 :
    Nat :=
  ec53021_2924_1_147 ec53021_2924_1_132

@[reducible] noncomputable def ec53021_2924_1_232 :
    Nat :=
  ec53021_2924_1_11 ec53021_2924_1_226

@[reducible] noncomputable def ec53021_2924_1_233 :
    Nat :=
  ec53021_2924_1_147 ec53021_2924_1_138

@[reducible] noncomputable def ec53021_2924_1_234 :
    Nat :=
  ec53021_2924_1_146 ec53021_2924_1_138

@[reducible] noncomputable def ec53021_2924_1_235 :
    Nat :=
  Nat.mul (nat_lit 6) ec53021_2924_1_228

@[reducible] noncomputable def ec53021_2924_1_236 :
    Nat :=
  Nat.add ec53021_2924_1_121 ec53021_2924_1_166

@[reducible] noncomputable def ec53021_2924_1_237 :
    Nat :=
  Nat.mul (nat_lit 2) ec53021_2924_1_231

@[reducible] noncomputable def ec53021_2924_1_239 :
    Nat :=
  ec53021_2924_1_147 ec53021_2924_1_142

@[reducible] noncomputable def ec53021_2924_1_241 :
    Nat :=
  ec53021_2924_1_146 ec53021_2924_1_142

@[reducible] noncomputable def ec53021_2924_1_242 :
    Nat :=
  ec53021_2924_1_11 ec53021_2924_1_236

@[reducible] noncomputable def ec53021_2924_1_243 :
    Nat :=
  Nat.add ec53021_2924_1_140 ec53021_2924_1_148

@[reducible] noncomputable def ec53021_2924_1_244 :
    Nat :=
  Nat.add ec53021_2924_1_151 ec53021_2924_1_141

@[reducible] noncomputable def ec53021_2924_1_246 :
    Nat :=
  Nat.add ec53021_2924_1_125 ec53021_2924_1_186

@[reducible] noncomputable def ec53021_2924_1_247 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 314)) ec53021_2924_1_243

@[reducible] noncomputable def ec53021_2924_1_248 :
    Nat :=
  ec53021_2924_1_6 ec53021_2924_1_244

@[reducible] noncomputable def ec53021_2924_1_249 :
    Nat :=
  ec53021_2924_1_6 ec53021_2924_1_246

@[reducible] noncomputable def ec53021_2924_1_250 :
    Nat :=
  Nat.add ec53021_2924_1_164 ec53021_2924_1_149

theorem ec53021_2924_1_251 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec53021_2924_1_27 (ec53021_2924_1_245 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec53021_2924_1_27 (ec53021_2924_1_245 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_2924_1_27 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 20) ec53021_2924_1_27 (ec53021_2924_1_245 P)

theorem ec53021_2924_1_252 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec53021_2924_1_27 (ec53021_2924_1_245 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec53021_2924_1_27 (ec53021_2924_1_245 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_2924_1_27 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 20) ec53021_2924_1_27 (ec53021_2924_1_245 P)

theorem ec53021_2924_1_254 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec53021_2924_1_27 (ec53021_2924_1_245 P) ec53021_2924_1_27 (ec53021_2924_1_245 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 20) ec53021_2924_1_27 (ec53021_2924_1_245 P)

@[reducible] noncomputable def ec53021_2924_1_255 :
    Nat :=
  Nat.add ec53021_2924_1_154 ec53021_2924_1_172

@[reducible] noncomputable def ec53021_2924_1_256 :
    Nat :=
  ec53021_2924_1_11 ec53021_2924_1_250

@[reducible] noncomputable def ec53021_2924_1_257 :
    Nat :=
  Nat.add ec53021_2924_1_174 ec53021_2924_1_157

@[reducible] noncomputable def ec53021_2924_1_258 :
    Nat :=
  ec53021_2924_1_0 ec53021_2924_1_255

@[reducible] noncomputable def ec53021_2924_1_259 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 13695)) ec53021_2924_1_257

@[reducible] noncomputable def ec53021_2924_1_261 :
    Nat :=
  Nat.add ec53021_2924_1_167 ec53021_2924_1_188

@[reducible] noncomputable def ec53021_2924_1_262 :
    Nat :=
  Nat.add ec53021_2924_1_193 ec53021_2924_1_162

@[reducible] noncomputable def ec53021_2924_1_263 :
    Nat :=
  Nat.add ec53021_2924_1_187 ec53021_2924_1_173

@[reducible] noncomputable def ec53021_2924_1_264 :
    Nat :=
  ec53021_2924_1_11 ec53021_2924_1_261

@[reducible] noncomputable def ec53021_2924_1_265 :
    Nat :=
  Nat.add ec53021_2924_1_129 ec53021_2924_1_218

@[reducible] noncomputable def ec53021_2924_1_266 :
    Nat :=
  ec53021_2924_1_5 ec53021_2924_1_262

@[reducible] noncomputable def ec53021_2924_1_267 :
    Nat :=
  ec53021_2924_1_6 ec53021_2924_1_263

@[reducible] noncomputable def ec53021_2924_1_268 :
    Nat :=
  Nat.add ec53021_2924_1_185 ec53021_2924_1_190

@[reducible] noncomputable def ec53021_2924_1_269 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 8)) ec53021_2924_1_268

@[reducible] noncomputable def ec53021_2924_1_270 :
    Nat :=
  Nat.add ec53021_2924_1_230 ec53021_2924_1_126

@[reducible] noncomputable def ec53021_2924_1_271 :
    Nat :=
  Nat.add ec53021_2924_1_192 ec53021_2924_1_200

@[reducible] noncomputable def ec53021_2924_1_272 :
    Nat :=
  ec53021_2924_1_6 ec53021_2924_1_270

@[reducible] noncomputable def ec53021_2924_1_273 :
    Nat :=
  ec53021_2924_1_7 ec53021_2924_1_271

@[reducible] noncomputable def ec53021_2924_1_275 :
    Nat :=
  Nat.add ec53021_2924_1_198 ec53021_2924_1_205

@[reducible] noncomputable def ec53021_2924_1_277 :
    Nat :=
  Nat.add ec53021_2924_1_199 ec53021_2924_1_208

@[reducible] noncomputable def ec53021_2924_1_278 :
    Nat :=
  ec53021_2924_1_7 ec53021_2924_1_275

@[reducible] noncomputable def ec53021_2924_1_279 :
    Nat :=
  Nat.add ec53021_2924_1_201 ec53021_2924_1_211

@[reducible] noncomputable def ec53021_2924_1_280 :
    Nat :=
  Nat.add ec53021_2924_1_204 ec53021_2924_1_207

@[reducible] noncomputable def ec53021_2924_1_281 :
    Nat :=
  ec53021_2924_1_7 ec53021_2924_1_277

@[reducible] noncomputable def ec53021_2924_1_282 :
    Nat :=
  Nat.add ec53021_2924_1_159 ec53021_2924_1_233

@[reducible] noncomputable def ec53021_2924_1_283 :
    Nat :=
  ec53021_2924_1_7 ec53021_2924_1_279

@[reducible] noncomputable def ec53021_2924_1_284 :
    Nat :=
  Nat.add ec53021_2924_1_175 ec53021_2924_1_231

@[reducible] noncomputable def ec53021_2924_1_285 :
    Nat :=
  Nat.add ec53021_2924_1_235 ec53021_2924_1_165

@[reducible] noncomputable def ec53021_2924_1_286 :
    Nat :=
  ec53021_2924_1_5 ec53021_2924_1_282

@[reducible] noncomputable def ec53021_2924_1_287 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1919)) ec53021_2924_1_284

@[reducible] noncomputable def ec53021_2924_1_288 :
    Nat :=
  Nat.add ec53021_2924_1_225 ec53021_2924_1_197

@[reducible] noncomputable def ec53021_2924_1_289 :
    Nat :=
  Nat.add ec53021_2924_1_191 ec53021_2924_1_231

@[reducible] noncomputable def ec53021_2924_1_290 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 767)) ec53021_2924_1_288

@[reducible] noncomputable def ec53021_2924_1_291 :
    Nat :=
  Nat.add ec53021_2924_1_213 ec53021_2924_1_216

theorem ec53021_2924_1_293 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec53021_2924_1_32 ec53021_2924_1_150 ec53021_2924_1_4 ec53021_2924_1_60 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4000004) ec53021_2924_1_32 ec53021_2924_1_150 ec53021_2924_1_4 ec53021_2924_1_111 ec53021_2924_1_60 ec53021_2924_1_179

@[reducible] noncomputable def ec53021_2924_1_294 :
    Nat :=
  Nat.add ec53021_2924_1_219 ec53021_2924_1_222

@[reducible] noncomputable def ec53021_2924_1_295 :
    Nat :=
  Nat.add ec53021_2924_1_220 ec53021_2924_1_229

@[reducible] noncomputable def ec53021_2924_1_296 :
    Nat :=
  Nat.add ec53021_2924_1_217 ec53021_2924_1_239

@[reducible] noncomputable def ec53021_2924_1_297 :
    Nat :=
  ec53021_2924_1_7 ec53021_2924_1_295

@[reducible] noncomputable def ec53021_2924_1_298 :
    Nat :=
  Nat.add ec53021_2924_1_221 ec53021_2924_1_237

@[reducible] noncomputable def ec53021_2924_1_299 :
    Nat :=
  ec53021_2924_1_7 ec53021_2924_1_296

@[reducible] noncomputable def ec53021_2924_1_300 :
    Nat :=
  Nat.add ec53021_2924_1_234 ec53021_2924_1_224

@[reducible] noncomputable def ec53021_2924_1_301 :
    Nat :=
  ec53021_2924_1_7 ec53021_2924_1_298

@[reducible] noncomputable def ec53021_2924_1_302 :
    Nat :=
  ec53021_2924_1_5 ec53021_2924_1_300

@[reducible] noncomputable def ec53021_2924_1_304 :
    Nat :=
  Nat.add ec53021_2924_1_227 ec53021_2924_1_248

@[reducible] noncomputable def ec53021_2924_1_305 :
    Nat :=
  Nat.add ec53021_2924_1_285 ec53021_2924_1_160

@[reducible] noncomputable def ec53021_2924_1_306 :
    Nat :=
  ec53021_2924_1_5 ec53021_2924_1_305

@[reducible] noncomputable def ec53021_2924_1_307 :
    Nat :=
  Nat.add ec53021_2924_1_259 ec53021_2924_1_232

@[reducible] noncomputable def ec53021_2924_1_308 :
    Nat :=
  Nat.add ec53021_2924_1_280 ec53021_2924_1_202

@[reducible] noncomputable def ec53021_2924_1_309 :
    Nat :=
  ec53021_2924_1_7 ec53021_2924_1_308

@[reducible] noncomputable def ec53021_2924_1_311 :
    Nat :=
  Nat.add ec53021_2924_1_242 ec53021_2924_1_265

@[reducible] noncomputable def ec53021_2924_1_312 :
    Nat :=
  Nat.add ec53021_2924_1_264 ec53021_2924_1_249

@[reducible] noncomputable def ec53021_2924_1_313 :
    Nat :=
  Nat.add ec53021_2924_1_247 ec53021_2924_1_267

@[reducible] noncomputable def ec53021_2924_1_314 :
    Nat :=
  Nat.add ec53021_2924_1_210 ec53021_2924_1_291

@[reducible] noncomputable def ec53021_2924_1_315 :
    Nat :=
  Nat.add ec53021_2924_1_299 ec53021_2924_1_168

@[reducible] noncomputable def ec53021_2924_1_316 :
    Nat :=
  ec53021_2924_1_7 ec53021_2924_1_314

@[reducible] noncomputable def ec53021_2924_1_318 :
    Nat :=
  Nat.add ec53021_2924_1_214 ec53021_2924_1_294

@[reducible] noncomputable def ec53021_2924_1_319 :
    Nat :=
  Nat.add ec53021_2924_1_241 ec53021_2924_1_289

@[reducible] noncomputable def ec53021_2924_1_320 :
    Nat :=
  ec53021_2924_1_7 ec53021_2924_1_318

@[reducible] noncomputable def ec53021_2924_1_321 :
    Nat :=
  ec53021_2924_1_7 ec53021_2924_1_319

@[reducible] noncomputable def ec53021_2924_1_323 :
    Nat :=
  Nat.add ec53021_2924_1_273 ec53021_2924_1_278

@[reducible] noncomputable def ec53021_2924_1_325 :
    Nat :=
  Nat.add ec53021_2924_1_287 ec53021_2924_1_286

theorem ec53021_2924_1_327 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec53021_2924_1_27 (ec53021_2924_1_245 P) ec53021_2924_1_8 (ec53021_2924_1_196 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 20) ec53021_2924_1_27 (ec53021_2924_1_245 P) ec53021_2924_1_8 (ec53021_2924_1_104 P) (ec53021_2924_1_196 P) (ec53021_2924_1_254 P)

@[reducible] noncomputable def ec53021_2924_1_328 :
    Nat :=
  Nat.add ec53021_2924_1_281 ec53021_2924_1_297

@[reducible] noncomputable def ec53021_2924_1_329 :
    Nat :=
  Nat.add ec53021_2924_1_272 ec53021_2924_1_304

@[reducible] noncomputable def ec53021_2924_1_330 :
    Nat :=
  Nat.add ec53021_2924_1_306 ec53021_2924_1_266

@[reducible] noncomputable def ec53021_2924_1_331 :
    Nat :=
  Nat.add ec53021_2924_1_256 ec53021_2924_1_312

@[reducible] noncomputable def ec53021_2924_1_332 :
    Nat :=
  Nat.add ec53021_2924_1_302 ec53021_2924_1_290

@[reducible] noncomputable def ec53021_2924_1_334 :
    Nat :=
  Nat.add ec53021_2924_1_283 ec53021_2924_1_309

@[reducible] noncomputable def ec53021_2924_1_336 :
    Nat :=
  Nat.add ec53021_2924_1_258 ec53021_2924_1_323

theorem ec53021_2924_1_337 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3058736) ec53021_2924_1_113 (ec53021_2924_1_335 P r) ec53021_2924_1_113 (ec53021_2924_1_335 P r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 3058736) ec53021_2924_1_113 (ec53021_2924_1_335 P r)

theorem ec53021_2924_1_338 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3058736) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3058736) ec53021_2924_1_113 (ec53021_2924_1_335 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3058736) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3058736) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3058736) ec53021_2924_1_113 (ec53021_2924_1_335 P r) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 3058736) ec53021_2924_1_113 (ec53021_2924_1_335 P r)

theorem ec53021_2924_1_340 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3058736) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3058736) ec53021_2924_1_113 (ec53021_2924_1_335 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3058736) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3058736) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3058736) ec53021_2924_1_113 (ec53021_2924_1_335 P r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_2924_1_113 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 3058736) ec53021_2924_1_113 (ec53021_2924_1_335 P r)

theorem ec53021_2924_1_341 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3058736) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3058736) ec53021_2924_1_113 (ec53021_2924_1_335 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3058736) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3058736) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3058736) ec53021_2924_1_113 (ec53021_2924_1_335 P r)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_2924_1_113 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 3058736) ec53021_2924_1_113 (ec53021_2924_1_335 P r)

theorem ec53021_2924_1_342 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2924_1_339 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2924_1_339 P r) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2924_1_339 P r) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53021_2924_1_339 P r)

theorem ec53021_2924_1_343 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2924_1_339 P r) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2924_1_339 P r) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53021_2924_1_339 P r)

theorem ec53021_2924_1_344 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2924_1_339 P r) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2924_1_339 P r) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2924_1_339 P r) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53021_2924_1_339 P r)

theorem ec53021_2924_1_345 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2924_1_339 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2924_1_339 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53021_2924_1_339 P r)

theorem ec53021_2924_1_346 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2924_1_339 P r) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2924_1_339 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec53021_2924_1_339 P r)

theorem ec53021_2924_1_347 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2924_1_339 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2924_1_339 P r) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2924_1_339 P r) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec53021_2924_1_339 P r)

theorem ec53021_2924_1_348 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2924_1_339 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2924_1_339 P r) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2924_1_339 P r) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec53021_2924_1_339 P r)

@[reducible] noncomputable def ec53021_2924_1_349 :
    Nat :=
  Nat.add ec53021_2924_1_313 ec53021_2924_1_307

@[reducible] noncomputable def ec53021_2924_1_351 :
    Nat :=
  Nat.add ec53021_2924_1_269 ec53021_2924_1_332

@[reducible] noncomputable def ec53021_2924_1_352 :
    Nat :=
  Nat.add ec53021_2924_1_301 ec53021_2924_1_325

@[reducible] noncomputable def ec53021_2924_1_353 :
    Nat :=
  Nat.add ec53021_2924_1_316 ec53021_2924_1_320

@[reducible] noncomputable def ec53021_2924_1_355 :
    Nat :=
  Nat.add ec53021_2924_1_311 ec53021_2924_1_331

@[reducible] noncomputable def ec53021_2924_1_357 :
    Nat :=
  Nat.add ec53021_2924_1_321 ec53021_2924_1_334

@[reducible] noncomputable def ec53021_2924_1_358 :
    Nat :=
  Nat.add ec53021_2924_1_315 ec53021_2924_1_336

@[reducible] noncomputable def ec53021_2924_1_362 :
    Nat :=
  Nat.add ec53021_2924_1_329 ec53021_2924_1_349

@[reducible] noncomputable def ec53021_2924_1_364 :
    Nat :=
  Nat.add ec53021_2924_1_330 ec53021_2924_1_351

@[reducible] noncomputable def ec53021_2924_1_365 :
    Nat :=
  Nat.add ec53021_2924_1_328 ec53021_2924_1_352

theorem ec53021_2924_1_368 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 202000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 202000) ec53021_2924_1_145 (ec53021_2924_1_367 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 202000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 202000) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 202000) ec53021_2924_1_145 (ec53021_2924_1_367 P r) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 202000) ec53021_2924_1_145 (ec53021_2924_1_367 P r)

theorem ec53021_2924_1_369 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 202000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 202000) ec53021_2924_1_145 (ec53021_2924_1_367 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 202000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 202000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 202000) ec53021_2924_1_145 (ec53021_2924_1_367 P r)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_2924_1_145 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 202000) ec53021_2924_1_145 (ec53021_2924_1_367 P r)

theorem ec53021_2924_1_371 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 202000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 202000) ec53021_2924_1_145 (ec53021_2924_1_367 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 202000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 202000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 202000) ec53021_2924_1_145 (ec53021_2924_1_367 P r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_2924_1_145 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 202000) ec53021_2924_1_145 (ec53021_2924_1_367 P r)

theorem ec53021_2924_1_372 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 202000) ec53021_2924_1_145 (ec53021_2924_1_367 P r) ec53021_2924_1_145 (ec53021_2924_1_367 P r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 202000) ec53021_2924_1_145 (ec53021_2924_1_367 P r)

theorem ec53021_2924_1_373 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2924_1_370 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2924_1_370 P r) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2924_1_370 P r) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53021_2924_1_370 P r)

theorem ec53021_2924_1_374 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2924_1_370 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2924_1_370 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2924_1_370 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec53021_2924_1_370 P r)

theorem ec53021_2924_1_375 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2924_1_370 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2924_1_370 P r) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2924_1_370 P r) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec53021_2924_1_370 P r)

theorem ec53021_2924_1_376 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2924_1_370 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2924_1_370 P r) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2924_1_370 P r) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec53021_2924_1_370 P r)

theorem ec53021_2924_1_377 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2924_1_370 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2924_1_370 P r) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2924_1_370 P r) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec53021_2924_1_370 P r)

theorem ec53021_2924_1_378 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2924_1_370 P r) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2924_1_370 P r) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2924_1_370 P r) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53021_2924_1_370 P r)

theorem ec53021_2924_1_379 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2924_1_370 P r) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2924_1_370 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec53021_2924_1_370 P r)

theorem ec53021_2924_1_380 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2924_1_370 P r) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2924_1_370 P r) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2924_1_370 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec53021_2924_1_370 P r)

theorem ec53021_2924_1_381 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2924_1_370 P r) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2924_1_370 P r) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53021_2924_1_370 P r)

theorem ec53021_2924_1_382 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2924_1_370 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2924_1_370 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53021_2924_1_370 P r)

theorem ec53021_2924_1_383 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2924_1_370 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53021_2924_1_24 P)) ec53021_2924_1_195 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2924_1_370 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (ec53021_2924_1_24 P))) (Nat.mul n ec53021_2924_1_195) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_382 P r (ec53021_2924_1_24 P) ec53021_2924_1_195

@[reducible] noncomputable def ec53021_2924_1_384 :
    Nat :=
  Nat.add ec53021_2924_1_353 ec53021_2924_1_357

theorem ec53021_2924_1_385 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3058736) ec53021_2924_1_113 (ec53021_2924_1_335 P r) ec53021_2924_1_108 (ec53021_2924_1_326 P r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_338 P r ec53021_2924_1_108 ec53021_2924_1_120 (ec53021_2924_1_326 P r) (ec53021_2924_1_337 P r)

@[reducible] noncomputable def ec53021_2924_1_386 :
    Nat :=
  Nat.add ec53021_2924_1_358 ec53021_2924_1_365

theorem ec53021_2924_1_387 :
    @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53021_2924_1_111 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4000004) ec53021_2924_1_32 ec53021_2924_1_150 (Nat.add ec53021_2924_1_67 ec53021_2924_1_85) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53021_2924_1_111 (nat_lit 0) (ec53021_2924_1_38 ec53021_2924_1_4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec53021_2924_1_176) (ec53021_2924_1_177 ec53021_2924_1_4 ec53021_2924_1_111 ec53021_2924_1_60 ec53021_2924_1_179) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec53021_2924_1_176 ec53021_2924_1_67 ec53021_2924_1_85 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec53021_2924_1_176 ec53021_2924_1_51 Bool.true (nat_lit 999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec53021_2924_1_176 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53021_2924_1_33 (nat_lit 0) ec53021_2924_1_49 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec53021_2924_1_176) (ec53021_2924_1_180 (nat_lit 1) ec53021_2924_1_33 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec53021_2924_1_293) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec53021_2924_1_176 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) ec53021_2924_1_33) ec53021_2924_1_111 ec53021_2924_1_53 ec53021_2924_1_56 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec53021_2924_1_176 ec53021_2924_1_33 ec53021_2924_1_44 (nat_lit 1000000) (ec53021_2924_1_177 (nat_lit 1) ec53021_2924_1_33 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec53021_2924_1_293)) (ec53021_2924_1_180 ec53021_2924_1_4 ec53021_2924_1_111 ec53021_2924_1_60 ec53021_2924_1_179) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec53021_2924_1_111 ec53021_2924_1_33 Bool.false (nat_lit 1000000) (nat_lit 0) ec53021_2924_1_107)))

theorem ec53021_2924_1_388 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53021_2924_1_21 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53021_2924_1_111 (ec53021_2924_1_21 P) ec53021_2924_1_387 (ec53021_2924_1_117 P)

theorem ec53021_2924_1_389 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec53021_2924_1_111) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53021_2924_1_21 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true ec53021_2924_1_111 (ec53021_2924_1_21 P) (ec53021_2924_1_117 P) ec53021_2924_1_387

theorem ec53021_2924_1_390 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53021_2924_1_13 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53021_2924_1_21 P) (ec53021_2924_1_13 P) (ec53021_2924_1_388 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s_hi P)

theorem ec53021_2924_1_391 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53021_2924_1_21 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53021_2924_1_13 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true (ec53021_2924_1_21 P) (ec53021_2924_1_13 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s_hi P) (ec53021_2924_1_388 P)

theorem ec53021_2924_1_392 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec53021_2924_1_13 P) ec53021_2924_1_20) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec53021_2924_1_74 P).1 (ec53021_2924_1_390 P)

theorem ec53021_2924_1_393 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3058736) ec53021_2924_1_113 (ec53021_2924_1_335 P r)) (ec53021_2924_1_45 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_2924_1_113 ec53021_2924_1_95) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_341 P r ec53021_2924_1_95 (ec53021_2924_1_45 P) (ec53021_2924_1_322 P r) (ec53021_2924_1_385 P r)

theorem ec53021_2924_1_394 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3058736) ec53021_2924_1_113 (ec53021_2924_1_335 P r) ec53021_2924_1_95 (ec53021_2924_1_322 P r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_338 P r ec53021_2924_1_95 (ec53021_2924_1_45 P) (ec53021_2924_1_322 P r) (ec53021_2924_1_385 P r)

@[reducible] noncomputable def ec53021_2924_1_395 :
    Nat :=
  Nat.add ec53021_2924_1_364 ec53021_2924_1_384

theorem ec53021_2924_1_396 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3058736) ec53021_2924_1_113 (ec53021_2924_1_335 P r) ec53021_2924_1_90 (ec53021_2924_1_310 P r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_338 P r ec53021_2924_1_90 (ec53021_2924_1_110 P) (ec53021_2924_1_310 P r) (ec53021_2924_1_394 P r)

theorem ec53021_2924_1_397 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 202000) ec53021_2924_1_145 (ec53021_2924_1_367 P r) ec53021_2924_1_142 (ec53021_2924_1_366 P r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_368 P r ec53021_2924_1_142 (ec53021_2924_1_181 P) (ec53021_2924_1_366 P r) (ec53021_2924_1_372 P r)

theorem ec53021_2924_1_398 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3058736) ec53021_2924_1_113 (ec53021_2924_1_335 P r) ec53021_2924_1_82 (ec53021_2924_1_303 P r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_338 P r ec53021_2924_1_82 (ec53021_2924_1_24 P) (ec53021_2924_1_303 P r) (ec53021_2924_1_396 P r)

theorem ec53021_2924_1_399 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_2924_1_94 P) (ec53021_2924_1_91 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec53021_2924_1_155 P).1 ((ec53021_2924_1_73 P).1 (ec53021_2924_1_390 P)) ((ec53021_2924_1_72 P).1 (ec53021_2924_1_390 P))

theorem ec53021_2924_1_400 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3058736) ec53021_2924_1_113 (ec53021_2924_1_335 P r) ec53021_2924_1_79 (ec53021_2924_1_276 P r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_338 P r ec53021_2924_1_79 (ec53021_2924_1_102 P) (ec53021_2924_1_276 P r) (ec53021_2924_1_398 P r)

theorem ec53021_2924_1_401 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3058736) ec53021_2924_1_113 (ec53021_2924_1_335 P r) ec53021_2924_1_70 (ec53021_2924_1_260 P r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_338 P r ec53021_2924_1_70 ec53021_2924_1_15 (ec53021_2924_1_260 P r) (ec53021_2924_1_400 P r)

theorem ec53021_2924_1_402 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3058736) ec53021_2924_1_113 (ec53021_2924_1_335 P r) ec53021_2924_1_59 (ec53021_2924_1_240 P r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_338 P r ec53021_2924_1_59 ec53021_2924_1_19 (ec53021_2924_1_240 P r) (ec53021_2924_1_401 P r)

theorem ec53021_2924_1_403 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 202000) ec53021_2924_1_145 (ec53021_2924_1_367 P r) ec53021_2924_1_138 (ec53021_2924_1_363 P r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_368 P r ec53021_2924_1_138 ec53021_2924_1_120 (ec53021_2924_1_363 P r) (ec53021_2924_1_397 P r)

theorem ec53021_2924_1_404 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3058736) ec53021_2924_1_113 (ec53021_2924_1_335 P r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53021_2924_1_98) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_2924_1_113 ec53021_2924_1_52) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_340 P r ec53021_2924_1_52 ec53021_2924_1_98 (ec53021_2924_1_163 P r) (ec53021_2924_1_402 P r)

theorem ec53021_2924_1_405 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3058736) ec53021_2924_1_113 (ec53021_2924_1_335 P r) ec53021_2924_1_52 (ec53021_2924_1_163 P r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_338 P r ec53021_2924_1_52 ec53021_2924_1_98 (ec53021_2924_1_163 P r) (ec53021_2924_1_402 P r)

theorem ec53021_2924_1_406 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3058736) ec53021_2924_1_113 (ec53021_2924_1_335 P r) ec53021_2924_1_48 (ec53021_2924_1_130 P r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_338 P r ec53021_2924_1_48 ec53021_2924_1_14 (ec53021_2924_1_130 P r) (ec53021_2924_1_405 P r)

theorem ec53021_2924_1_407 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3058736) ec53021_2924_1_113 (ec53021_2924_1_335 P r) ec53021_2924_1_30 (ec53021_2924_1_97 P r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_338 P r ec53021_2924_1_30 ec53021_2924_1_17 (ec53021_2924_1_97 P r) (ec53021_2924_1_406 P r)

theorem ec53021_2924_1_408 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3058736) ec53021_2924_1_113 (ec53021_2924_1_335 P r) ec53021_2924_1_9 ec53021_2924_1_58 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_338 P r ec53021_2924_1_9 (ec53021_2924_1_22 P r) ec53021_2924_1_58 (ec53021_2924_1_407 P r)

theorem ec53021_2924_1_409 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 202000) ec53021_2924_1_145 (ec53021_2924_1_367 P r) ec53021_2924_1_132 (ec53021_2924_1_361 P r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_368 P r ec53021_2924_1_132 ec53021_2924_1_14 (ec53021_2924_1_361 P r) (ec53021_2924_1_403 P r)

theorem ec53021_2924_1_410 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 202000) ec53021_2924_1_145 (ec53021_2924_1_367 P r)) ec53021_2924_1_14 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_2924_1_145 ec53021_2924_1_132) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_369 P r ec53021_2924_1_132 ec53021_2924_1_14 (ec53021_2924_1_361 P r) (ec53021_2924_1_403 P r)

theorem ec53021_2924_1_411 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 202000) ec53021_2924_1_145 (ec53021_2924_1_367 P r)) (ec53021_2924_1_45 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_2924_1_145 ec53021_2924_1_127) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_369 P r ec53021_2924_1_127 (ec53021_2924_1_45 P) (ec53021_2924_1_360 P r) (ec53021_2924_1_409 P r)

theorem ec53021_2924_1_412 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 202000) ec53021_2924_1_145 (ec53021_2924_1_367 P r) ec53021_2924_1_127 (ec53021_2924_1_360 P r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_368 P r ec53021_2924_1_127 (ec53021_2924_1_45 P) (ec53021_2924_1_360 P r) (ec53021_2924_1_409 P r)

theorem ec53021_2924_1_413 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 202000) ec53021_2924_1_145 (ec53021_2924_1_367 P r) ec53021_2924_1_123 (ec53021_2924_1_359 P r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_368 P r ec53021_2924_1_123 ec53021_2924_1_16 (ec53021_2924_1_359 P r) (ec53021_2924_1_412 P r)

theorem ec53021_2924_1_414 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 202000) ec53021_2924_1_145 (ec53021_2924_1_367 P r) ec53021_2924_1_118 (ec53021_2924_1_356 P r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_368 P r ec53021_2924_1_118 (ec53021_2924_1_109 P) (ec53021_2924_1_356 P r) (ec53021_2924_1_413 P r)

theorem ec53021_2924_1_415 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2924_1_339 P r) (Nat.add ec53021_2924_1_153 ec53021_2924_1_124) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_347 P r (ec53021_2924_1_102 P) (ec53021_2924_1_22 P r) ec53021_2924_1_153 ec53021_2924_1_124 (ec53021_2924_1_340 P r ec53021_2924_1_79 (ec53021_2924_1_102 P) (ec53021_2924_1_276 P r) (ec53021_2924_1_398 P r)) (ec53021_2924_1_341 P r ec53021_2924_1_9 (ec53021_2924_1_22 P r) ec53021_2924_1_58 (ec53021_2924_1_407 P r)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true (ec53021_2924_1_92 P) (ec53021_2924_1_12 P r) (ec53021_2924_1_2 P r) (ec53021_2924_1_392 P))

theorem ec53021_2924_1_416 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2924_1_339 P r) ec53021_2924_1_248 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2924_1_339 P r) (Nat.add ec53021_2924_1_227 ec53021_2924_1_248) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_344 P r ec53021_2924_1_227 ec53021_2924_1_248 Bool.false Bool.false (ec53021_2924_1_343 P r ec53021_2924_1_223 Bool.false (nat_lit 80639) (ec53021_2924_1_348 P r ec53021_2924_1_98 ec53021_2924_1_14 ec53021_2924_1_135 ec53021_2924_1_133 (ec53021_2924_1_404 P r) (ec53021_2924_1_341 P r ec53021_2924_1_48 ec53021_2924_1_14 (ec53021_2924_1_130 P r) (ec53021_2924_1_405 P r)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true)))

theorem ec53021_2924_1_417 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @Eq.{1} Real ec53021_2924_1_98 ec53021_2924_1_33 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2924_1_339 P r) (Nat.add ec53021_2924_1_116 ec53021_2924_1_136) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_348 P r ec53021_2924_1_33 ec53021_2924_1_98 ec53021_2924_1_116 ec53021_2924_1_136 (ec53021_2924_1_340 P r (nat_lit 1) ec53021_2924_1_33 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3058736)) (ec53021_2924_1_408 P r)) (ec53021_2924_1_341 P r ec53021_2924_1_52 ec53021_2924_1_98 (ec53021_2924_1_163 P r) (ec53021_2924_1_402 P r))

theorem ec53021_2924_1_418 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2924_1_339 P r) (Nat.add ec53021_2924_1_116 ec53021_2924_1_136) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_417 P r ec53021_2924_1_131

theorem ec53021_2924_1_419 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2924_1_370 P r) ec53021_2924_1_16 ec53021_2924_1_222 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2924_1_370 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_2924_1_109 P) ec53021_2924_1_16) (Nat.add ec53021_2924_1_219 ec53021_2924_1_222) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_380 P r (ec53021_2924_1_109 P) ec53021_2924_1_16 ec53021_2924_1_219 ec53021_2924_1_222 (ec53021_2924_1_369 P r ec53021_2924_1_118 (ec53021_2924_1_109 P) (ec53021_2924_1_356 P r) (ec53021_2924_1_413 P r))

theorem ec53021_2924_1_420 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2924_1_370 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec53021_2924_1_45 P)) ec53021_2924_1_229 → @Eq.{1} Real (ec53021_2924_1_109 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec53021_2924_1_45 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2924_1_370 P r) (Nat.add ec53021_2924_1_220 ec53021_2924_1_229) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_375 P r (ec53021_2924_1_109 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec53021_2924_1_45 P)) ec53021_2924_1_220 ec53021_2924_1_229 (ec53021_2924_1_371 P r ec53021_2924_1_118 (ec53021_2924_1_109 P) (ec53021_2924_1_356 P r) (ec53021_2924_1_413 P r))

theorem ec53021_2924_1_421 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2924_1_339 P r) (Nat.mul (Nat.succ (nat_lit 63)) ec53021_2924_1_226) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_343 P r ec53021_2924_1_226 Bool.false (nat_lit 63) (ec53021_2924_1_415 P r)

theorem ec53021_2924_1_422 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 202000) ec53021_2924_1_145 (ec53021_2924_1_367 P r) ec53021_2924_1_112 (ec53021_2924_1_354 P r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_368 P r ec53021_2924_1_112 (ec53021_2924_1_22 P r) (ec53021_2924_1_354 P r) (ec53021_2924_1_414 P r)

theorem ec53021_2924_1_423 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 202000) ec53021_2924_1_145 (ec53021_2924_1_367 P r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53021_2924_1_22 P r)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_2924_1_145 ec53021_2924_1_112) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_371 P r ec53021_2924_1_112 (ec53021_2924_1_22 P r) (ec53021_2924_1_354 P r) (ec53021_2924_1_414 P r)

theorem ec53021_2924_1_424 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 202000) ec53021_2924_1_145 (ec53021_2924_1_367 P r)) (ec53021_2924_1_22 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_2924_1_145 ec53021_2924_1_112) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_369 P r ec53021_2924_1_112 (ec53021_2924_1_22 P r) (ec53021_2924_1_354 P r) (ec53021_2924_1_414 P r)

theorem ec53021_2924_1_425 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2924_1_339 P r) (Nat.mul (Nat.succ (nat_lit 267749)) ec53021_2924_1_215) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_343 P r ec53021_2924_1_215 Bool.false (nat_lit 267749) (ec53021_2924_1_418 P r)

theorem ec53021_2924_1_426 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @LE.le.{0} Real Real.instLE ec53021_2924_1_120 (ec53021_2924_1_45 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2924_1_370 P r) (Nat.add ec53021_2924_1_234 ec53021_2924_1_224) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_376 P r ec53021_2924_1_120 (ec53021_2924_1_45 P) ec53021_2924_1_234 ec53021_2924_1_224 (ec53021_2924_1_371 P r ec53021_2924_1_138 ec53021_2924_1_120 (ec53021_2924_1_363 P r) (ec53021_2924_1_397 P r)) (ec53021_2924_1_411 P r)

theorem ec53021_2924_1_427 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2924_1_370 P r) (ec53021_2924_1_181 P) ec53021_2924_1_239 → @LE.le.{0} Real Real.instLE (ec53021_2924_1_22 P r) (ec53021_2924_1_181 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2924_1_370 P r) (Nat.add ec53021_2924_1_217 ec53021_2924_1_239) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_376 P r (ec53021_2924_1_22 P r) (ec53021_2924_1_181 P) ec53021_2924_1_217 ec53021_2924_1_239 (ec53021_2924_1_423 P r)

theorem ec53021_2924_1_428 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 202000) ec53021_2924_1_145 (ec53021_2924_1_367 P r)) (ec53021_2924_1_189 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_2924_1_145 ec53021_2924_1_105) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_369 P r ec53021_2924_1_105 (ec53021_2924_1_189 P) (ec53021_2924_1_350 P r) (ec53021_2924_1_422 P r)

theorem ec53021_2924_1_429 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 202000) ec53021_2924_1_145 (ec53021_2924_1_367 P r) ec53021_2924_1_105 (ec53021_2924_1_350 P r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_368 P r ec53021_2924_1_105 (ec53021_2924_1_189 P) (ec53021_2924_1_350 P r) (ec53021_2924_1_422 P r)

theorem ec53021_2924_1_430 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 202000) ec53021_2924_1_145 (ec53021_2924_1_367 P r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53021_2924_1_189 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_2924_1_145 ec53021_2924_1_105) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_371 P r ec53021_2924_1_105 (ec53021_2924_1_189 P) (ec53021_2924_1_350 P r) (ec53021_2924_1_422 P r)

theorem ec53021_2924_1_431 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2924_1_339 P r) (Nat.add ec53021_2924_1_264 ec53021_2924_1_249) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_344 P r ec53021_2924_1_264 ec53021_2924_1_249 Bool.false Bool.false (ec53021_2924_1_343 P r ec53021_2924_1_261 Bool.false (nat_lit 63) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec53021_2924_1_339 P r) (ec53021_2924_1_110 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec53021_2924_1_45 P)) ec53021_2924_1_167 ec53021_2924_1_188 (ec53021_2924_1_340 P r ec53021_2924_1_90 (ec53021_2924_1_110 P) (ec53021_2924_1_310 P r) (ec53021_2924_1_394 P r)) (ec53021_2924_1_346 P r (ec53021_2924_1_45 P) ec53021_2924_1_173 (nat_lit 4) (ec53021_2924_1_393 P r)) (ec53021_2924_1_43 P ec53021_2924_1_25 (@Eq.refl.{1} Bool Bool.true)).2.2.1)) (ec53021_2924_1_343 P r ec53021_2924_1_246 Bool.false (nat_lit 13439) (ec53021_2924_1_348 P r ec53021_2924_1_17 ec53021_2924_1_120 ec53021_2924_1_125 ec53021_2924_1_186 (ec53021_2924_1_340 P r ec53021_2924_1_30 ec53021_2924_1_17 (ec53021_2924_1_97 P r) (ec53021_2924_1_406 P r)) (ec53021_2924_1_341 P r ec53021_2924_1_108 ec53021_2924_1_120 (ec53021_2924_1_326 P r) (ec53021_2924_1_337 P r)) ec53021_2924_1_194))

theorem ec53021_2924_1_432 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2924_1_370 P r) (ec53021_2924_1_22 P r) ec53021_2924_1_216 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2924_1_370 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_2924_1_189 P) (ec53021_2924_1_22 P r)) (Nat.add ec53021_2924_1_213 ec53021_2924_1_216) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_380 P r (ec53021_2924_1_189 P) (ec53021_2924_1_22 P r) ec53021_2924_1_213 ec53021_2924_1_216 (ec53021_2924_1_428 P r)

theorem ec53021_2924_1_433 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2924_1_370 P r) (Nat.add ec53021_2924_1_234 ec53021_2924_1_224) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_426 P r (ec53021_2924_1_389 P)

theorem ec53021_2924_1_434 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2924_1_370 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_2924_1_109 P) ec53021_2924_1_16) ec53021_2924_1_294 → @Eq.{1} Real (ec53021_2924_1_189 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_2924_1_109 P) ec53021_2924_1_16) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2924_1_370 P r) (Nat.add ec53021_2924_1_214 ec53021_2924_1_294) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_375 P r (ec53021_2924_1_189 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_2924_1_109 P) ec53021_2924_1_16) ec53021_2924_1_214 ec53021_2924_1_294 (ec53021_2924_1_430 P r)

theorem ec53021_2924_1_435 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 202000) ec53021_2924_1_145 (ec53021_2924_1_367 P r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53021_2924_1_209 P r)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_2924_1_145 ec53021_2924_1_96) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_371 P r ec53021_2924_1_96 (ec53021_2924_1_209 P r) (ec53021_2924_1_333 P) (ec53021_2924_1_429 P r)

theorem ec53021_2924_1_436 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 202000) ec53021_2924_1_145 (ec53021_2924_1_367 P r)) (ec53021_2924_1_209 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_2924_1_145 ec53021_2924_1_96) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_369 P r ec53021_2924_1_96 (ec53021_2924_1_209 P r) (ec53021_2924_1_333 P) (ec53021_2924_1_429 P r)

theorem ec53021_2924_1_437 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 202000) ec53021_2924_1_145 (ec53021_2924_1_367 P r) ec53021_2924_1_96 (ec53021_2924_1_333 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_368 P r ec53021_2924_1_96 (ec53021_2924_1_209 P r) (ec53021_2924_1_333 P) (ec53021_2924_1_429 P r)

theorem ec53021_2924_1_438 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2924_1_370 P r) (Nat.mul (Nat.succ (nat_lit 383)) ec53021_2924_1_300) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_381 P r ec53021_2924_1_300 Bool.false (nat_lit 383) (ec53021_2924_1_433 P r)

theorem ec53021_2924_1_439 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @LE.le.{0} Real Real.instLE (ec53021_2924_1_22 P r) (ec53021_2924_1_181 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2924_1_370 P r) (Nat.add ec53021_2924_1_217 ec53021_2924_1_239) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_427 P r (ec53021_2924_1_369 P r ec53021_2924_1_142 (ec53021_2924_1_181 P) (ec53021_2924_1_366 P r) (ec53021_2924_1_372 P r))

theorem ec53021_2924_1_440 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 202000) ec53021_2924_1_145 (ec53021_2924_1_367 P r) ec53021_2924_1_89 (ec53021_2924_1_324 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_368 P r ec53021_2924_1_89 (ec53021_2924_1_100 P) (ec53021_2924_1_324 P) (ec53021_2924_1_437 P r)

theorem ec53021_2924_1_441 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 202000) ec53021_2924_1_145 (ec53021_2924_1_367 P r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53021_2924_1_100 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_2924_1_145 ec53021_2924_1_89) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_371 P r ec53021_2924_1_89 (ec53021_2924_1_100 P) (ec53021_2924_1_324 P) (ec53021_2924_1_437 P r)

theorem ec53021_2924_1_442 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 202000) ec53021_2924_1_145 (ec53021_2924_1_367 P r)) (ec53021_2924_1_100 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_2924_1_145 ec53021_2924_1_89) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_369 P r ec53021_2924_1_89 (ec53021_2924_1_100 P) (ec53021_2924_1_324 P) (ec53021_2924_1_437 P r)

theorem ec53021_2924_1_443 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2924_1_370 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_2924_1_189 P) (ec53021_2924_1_22 P r)) ec53021_2924_1_291 → @Eq.{1} Real (ec53021_2924_1_209 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_2924_1_189 P) (ec53021_2924_1_22 P r)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2924_1_370 P r) (Nat.add ec53021_2924_1_210 ec53021_2924_1_291) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_375 P r (ec53021_2924_1_209 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_2924_1_189 P) (ec53021_2924_1_22 P r)) ec53021_2924_1_210 ec53021_2924_1_291 (ec53021_2924_1_435 P r)

theorem ec53021_2924_1_444 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2924_1_339 P r) (Nat.add ec53021_2924_1_247 ec53021_2924_1_267) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_344 P r ec53021_2924_1_247 ec53021_2924_1_267 Bool.false Bool.false (ec53021_2924_1_343 P r ec53021_2924_1_243 Bool.false (nat_lit 314) (ec53021_2924_1_347 P r ec53021_2924_1_106 ec53021_2924_1_40 ec53021_2924_1_140 ec53021_2924_1_148 (ec53021_2924_1_345 P r ec53021_2924_1_98 ec53021_2924_1_135 (nat_lit 594) (ec53021_2924_1_404 P r)) (ec53021_2924_1_346 P r ec53021_2924_1_15 ec53021_2924_1_143 (nat_lit 256) (ec53021_2924_1_341 P r ec53021_2924_1_70 ec53021_2924_1_15 (ec53021_2924_1_260 P r) (ec53021_2924_1_400 P r))) ec53021_2924_1_69)) (ec53021_2924_1_343 P r ec53021_2924_1_263 Bool.false (nat_lit 13439) (ec53021_2924_1_347 P r ec53021_2924_1_120 (ec53021_2924_1_45 P) ec53021_2924_1_187 ec53021_2924_1_173 (ec53021_2924_1_340 P r ec53021_2924_1_108 ec53021_2924_1_120 (ec53021_2924_1_326 P r) (ec53021_2924_1_337 P r)) (ec53021_2924_1_393 P r) (ec53021_2924_1_389 P)))

theorem ec53021_2924_1_445 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @Eq.{1} Real ec53021_2924_1_17 ec53021_2924_1_64 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2924_1_339 P r) (Nat.add ec53021_2924_1_230 ec53021_2924_1_126) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_348 P r ec53021_2924_1_64 ec53021_2924_1_17 ec53021_2924_1_230 ec53021_2924_1_126 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec53021_2924_1_339 P r) ec53021_2924_1_39 ec53021_2924_1_19 ec53021_2924_1_137 ec53021_2924_1_139 (ec53021_2924_1_345 P r ec53021_2924_1_14 ec53021_2924_1_134 (nat_lit 6) (ec53021_2924_1_340 P r ec53021_2924_1_48 ec53021_2924_1_14 (ec53021_2924_1_130 P r) (ec53021_2924_1_405 P r))) (ec53021_2924_1_340 P r ec53021_2924_1_59 ec53021_2924_1_19 (ec53021_2924_1_240 P r) (ec53021_2924_1_401 P r))) (ec53021_2924_1_341 P r ec53021_2924_1_30 ec53021_2924_1_17 (ec53021_2924_1_97 P r) (ec53021_2924_1_406 P r))

theorem ec53021_2924_1_446 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2924_1_339 P r) (Nat.add ec53021_2924_1_230 ec53021_2924_1_126) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_445 P r ec53021_2924_1_68

theorem ec53021_2924_1_447 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2924_1_370 P r) ec53021_2924_1_290 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2924_1_370 P r) (Nat.add ec53021_2924_1_302 ec53021_2924_1_290) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_378 P r ec53021_2924_1_302 ec53021_2924_1_290 Bool.false Bool.false (ec53021_2924_1_438 P r)

theorem ec53021_2924_1_448 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2924_1_339 P r) (Nat.mul (Nat.succ (nat_lit 13439)) ec53021_2924_1_270) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_343 P r ec53021_2924_1_270 Bool.false (nat_lit 13439) (ec53021_2924_1_446 P r)

theorem ec53021_2924_1_449 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2924_1_339 P r) ec53021_2924_1_307 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2924_1_339 P r) (Nat.add ec53021_2924_1_313 ec53021_2924_1_307) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_344 P r ec53021_2924_1_313 ec53021_2924_1_307 Bool.false Bool.false (ec53021_2924_1_444 P r)

theorem ec53021_2924_1_450 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 202000) ec53021_2924_1_145 (ec53021_2924_1_367 P r)) (ec53021_2924_1_99 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_2924_1_145 ec53021_2924_1_83) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_369 P r ec53021_2924_1_83 (ec53021_2924_1_99 P) (ec53021_2924_1_317 P) (ec53021_2924_1_440 P r)

theorem ec53021_2924_1_451 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 202000) ec53021_2924_1_145 (ec53021_2924_1_367 P r) ec53021_2924_1_83 (ec53021_2924_1_317 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_368 P r ec53021_2924_1_83 (ec53021_2924_1_99 P) (ec53021_2924_1_317 P) (ec53021_2924_1_440 P r)

theorem ec53021_2924_1_452 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 202000) ec53021_2924_1_145 (ec53021_2924_1_367 P r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53021_2924_1_99 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_2924_1_145 ec53021_2924_1_83) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_371 P r ec53021_2924_1_83 (ec53021_2924_1_99 P) (ec53021_2924_1_317 P) (ec53021_2924_1_440 P r)

theorem ec53021_2924_1_453 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @Eq.{1} Real ec53021_2924_1_16 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec53021_2924_1_14) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2924_1_370 P r) (Nat.add ec53021_2924_1_221 ec53021_2924_1_237) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_375 P r ec53021_2924_1_16 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec53021_2924_1_14) ec53021_2924_1_221 ec53021_2924_1_237 (ec53021_2924_1_371 P r ec53021_2924_1_123 ec53021_2924_1_16 (ec53021_2924_1_359 P r) (ec53021_2924_1_412 P r)) (ec53021_2924_1_379 P r ec53021_2924_1_14 ec53021_2924_1_231 (nat_lit 2) (ec53021_2924_1_410 P r))

theorem ec53021_2924_1_454 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2924_1_370 P r) (Nat.add ec53021_2924_1_221 ec53021_2924_1_237) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_453 P r (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.true (nat_lit 4) (nat_lit 2) (nat_lit 2) (@Eq.refl.{1} Bool Bool.true))

theorem ec53021_2924_1_455 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2924_1_339 P r) ec53021_2924_1_304 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2924_1_339 P r) (Nat.add ec53021_2924_1_272 ec53021_2924_1_304) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_344 P r ec53021_2924_1_272 ec53021_2924_1_304 Bool.false Bool.false (ec53021_2924_1_448 P r)

theorem ec53021_2924_1_456 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2924_1_370 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53021_2924_1_100 P)) ec53021_2924_1_207 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2924_1_370 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_2924_1_99 P) (ec53021_2924_1_100 P))) (Nat.add ec53021_2924_1_204 ec53021_2924_1_207) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_374 P r (ec53021_2924_1_99 P) (ec53021_2924_1_100 P) ec53021_2924_1_204 ec53021_2924_1_207 (ec53021_2924_1_452 P r)

theorem ec53021_2924_1_457 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 202000) ec53021_2924_1_145 (ec53021_2924_1_367 P r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53021_2924_1_184 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_2924_1_145 ec53021_2924_1_80) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_371 P r ec53021_2924_1_80 (ec53021_2924_1_184 P) (ec53021_2924_1_292 P) (ec53021_2924_1_451 P r)

theorem ec53021_2924_1_458 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 202000) ec53021_2924_1_145 (ec53021_2924_1_367 P r) ec53021_2924_1_80 (ec53021_2924_1_292 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_368 P r ec53021_2924_1_80 (ec53021_2924_1_184 P) (ec53021_2924_1_292 P) (ec53021_2924_1_451 P r)

theorem ec53021_2924_1_459 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 202000) ec53021_2924_1_145 (ec53021_2924_1_367 P r)) (ec53021_2924_1_184 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_2924_1_145 ec53021_2924_1_80) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_369 P r ec53021_2924_1_80 (ec53021_2924_1_184 P) (ec53021_2924_1_292 P) (ec53021_2924_1_451 P r)

theorem ec53021_2924_1_460 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2924_1_370 P r) (Nat.mul (Nat.succ (nat_lit 127)) ec53021_2924_1_298) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_381 P r ec53021_2924_1_298 Bool.false (nat_lit 127) (ec53021_2924_1_454 P r)

theorem ec53021_2924_1_461 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 202000) ec53021_2924_1_145 (ec53021_2924_1_367 P r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53021_2924_1_24 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_2924_1_145 ec53021_2924_1_71) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_371 P r ec53021_2924_1_71 (ec53021_2924_1_24 P) (ec53021_2924_1_274 P) (ec53021_2924_1_458 P r)

theorem ec53021_2924_1_462 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 202000) ec53021_2924_1_145 (ec53021_2924_1_367 P r)) (ec53021_2924_1_24 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_2924_1_145 ec53021_2924_1_71) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_369 P r ec53021_2924_1_71 (ec53021_2924_1_24 P) (ec53021_2924_1_274 P) (ec53021_2924_1_458 P r)

theorem ec53021_2924_1_463 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 202000) ec53021_2924_1_145 (ec53021_2924_1_367 P r) ec53021_2924_1_71 (ec53021_2924_1_274 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_368 P r ec53021_2924_1_71 (ec53021_2924_1_24 P) (ec53021_2924_1_274 P) (ec53021_2924_1_458 P r)

theorem ec53021_2924_1_464 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2924_1_339 P r) (Nat.add ec53021_2924_1_259 ec53021_2924_1_232) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_344 P r ec53021_2924_1_259 ec53021_2924_1_232 Bool.false Bool.false (ec53021_2924_1_343 P r ec53021_2924_1_257 Bool.false (nat_lit 13695) (ec53021_2924_1_347 P r (ec53021_2924_1_45 P) (ec53021_2924_1_24 P) ec53021_2924_1_174 ec53021_2924_1_157 (ec53021_2924_1_340 P r ec53021_2924_1_95 (ec53021_2924_1_45 P) (ec53021_2924_1_322 P r) (ec53021_2924_1_385 P r)) (ec53021_2924_1_341 P r ec53021_2924_1_82 (ec53021_2924_1_24 P) (ec53021_2924_1_303 P r) (ec53021_2924_1_396 P r)) (ec53021_2924_1_391 P))) (ec53021_2924_1_421 P r)

theorem ec53021_2924_1_465 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2924_1_370 P r) (ec53021_2924_1_209 P r) ec53021_2924_1_211 → @LT.lt.{0} Real Real.instLT (ec53021_2924_1_184 P) (ec53021_2924_1_209 P r) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2924_1_370 P r) (Nat.add ec53021_2924_1_201 ec53021_2924_1_211) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_373 P r (ec53021_2924_1_184 P) (ec53021_2924_1_209 P r) ec53021_2924_1_201 ec53021_2924_1_211 (ec53021_2924_1_457 P r)

theorem ec53021_2924_1_466 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2924_1_370 P r) ec53021_2924_1_325 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2924_1_370 P r) (Nat.add ec53021_2924_1_301 ec53021_2924_1_325) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_378 P r ec53021_2924_1_301 ec53021_2924_1_325 Bool.false Bool.false (ec53021_2924_1_460 P r)

theorem ec53021_2924_1_467 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2924_1_339 P r) (Nat.add ec53021_2924_1_129 ec53021_2924_1_218) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_344 P r ec53021_2924_1_129 ec53021_2924_1_218 Bool.true Bool.false (ec53021_2924_1_343 P r ec53021_2924_1_122 Bool.true (nat_lit 267749) (ec53021_2924_1_342 P r OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53021_2924_1_33 (nat_lit 0) ec53021_2924_1_119 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec53021_2924_1_339 P r)) (ec53021_2924_1_341 P r (nat_lit 1) ec53021_2924_1_33 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3058736)) (ec53021_2924_1_408 P r)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec53021_2924_1_425 P r)

theorem ec53021_2924_1_468 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @Eq.{1} Real (ec53021_2924_1_109 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec53021_2924_1_45 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2924_1_370 P r) (Nat.add ec53021_2924_1_220 ec53021_2924_1_229) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_420 P r (ec53021_2924_1_379 P r (ec53021_2924_1_45 P) ec53021_2924_1_224 (nat_lit 3) (ec53021_2924_1_411 P r))

theorem ec53021_2924_1_469 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2924_1_370 P r) (Nat.add ec53021_2924_1_220 ec53021_2924_1_229) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_468 P r (ec53021_2924_1_81 P).2.1

theorem ec53021_2924_1_470 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2924_1_370 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 214) (ec53021_2924_1_24 P)) (Nat.mul (nat_lit 214) ec53021_2924_1_197) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_379 P r (ec53021_2924_1_24 P) ec53021_2924_1_197 (nat_lit 214) (ec53021_2924_1_462 P r)

theorem ec53021_2924_1_471 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2924_1_370 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 200) (ec53021_2924_1_24 P))) (Nat.mul (nat_lit 200) ec53021_2924_1_195) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_383 P r (nat_lit 200) (ec53021_2924_1_461 P r)

theorem ec53021_2924_1_472 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2924_1_370 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 20) (ec53021_2924_1_24 P))) (Nat.mul (nat_lit 20) ec53021_2924_1_195) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_383 P r (nat_lit 20) (ec53021_2924_1_461 P r)

theorem ec53021_2924_1_473 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 202000) ec53021_2924_1_145 (ec53021_2924_1_367 P r)) (ec53021_2924_1_102 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_2924_1_145 ec53021_2924_1_63) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_369 P r ec53021_2924_1_63 (ec53021_2924_1_102 P) ec53021_2924_1_238 (ec53021_2924_1_463 P r)

theorem ec53021_2924_1_474 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 202000) ec53021_2924_1_145 (ec53021_2924_1_367 P r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53021_2924_1_102 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_2924_1_145 ec53021_2924_1_63) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_371 P r ec53021_2924_1_63 (ec53021_2924_1_102 P) ec53021_2924_1_238 (ec53021_2924_1_463 P r)

theorem ec53021_2924_1_475 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 202000) ec53021_2924_1_145 (ec53021_2924_1_367 P r) ec53021_2924_1_63 ec53021_2924_1_238 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_368 P r ec53021_2924_1_63 (ec53021_2924_1_102 P) ec53021_2924_1_238 (ec53021_2924_1_463 P r)

theorem ec53021_2924_1_476 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2924_1_370 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_2924_1_109 P) ec53021_2924_1_16) (Nat.add ec53021_2924_1_219 ec53021_2924_1_222) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_419 P r (ec53021_2924_1_369 P r ec53021_2924_1_123 ec53021_2924_1_16 (ec53021_2924_1_359 P r) (ec53021_2924_1_412 P r))

theorem ec53021_2924_1_477 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2924_1_339 P r) (Nat.add ec53021_2924_1_227 ec53021_2924_1_248) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_416 P r (ec53021_2924_1_343 P r ec53021_2924_1_244 Bool.false (nat_lit 13439) (ec53021_2924_1_348 P r ec53021_2924_1_34 ec53021_2924_1_19 ec53021_2924_1_151 ec53021_2924_1_141 (ec53021_2924_1_345 P r ec53021_2924_1_15 ec53021_2924_1_144 (nat_lit 6) (ec53021_2924_1_340 P r ec53021_2924_1_70 ec53021_2924_1_15 (ec53021_2924_1_260 P r) (ec53021_2924_1_400 P r))) (ec53021_2924_1_341 P r ec53021_2924_1_59 ec53021_2924_1_19 (ec53021_2924_1_240 P r) (ec53021_2924_1_401 P r)) ec53021_2924_1_50))

theorem ec53021_2924_1_478 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 202000) ec53021_2924_1_145 (ec53021_2924_1_367 P r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53021_2924_1_15) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_2924_1_145 ec53021_2924_1_55) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_371 P r ec53021_2924_1_55 ec53021_2924_1_15 ec53021_2924_1_212 (ec53021_2924_1_475 P r)

theorem ec53021_2924_1_479 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 202000) ec53021_2924_1_145 (ec53021_2924_1_367 P r) ec53021_2924_1_55 ec53021_2924_1_212 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_368 P r ec53021_2924_1_55 ec53021_2924_1_15 ec53021_2924_1_212 (ec53021_2924_1_475 P r)

theorem ec53021_2924_1_480 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 202000) ec53021_2924_1_145 (ec53021_2924_1_367 P r)) ec53021_2924_1_15 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_2924_1_145 ec53021_2924_1_55) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_369 P r ec53021_2924_1_55 ec53021_2924_1_15 ec53021_2924_1_212 (ec53021_2924_1_475 P r)

theorem ec53021_2924_1_481 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2924_1_370 P r) (Nat.mul (Nat.succ (nat_lit 127)) ec53021_2924_1_295) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_381 P r ec53021_2924_1_295 Bool.false (nat_lit 127) (ec53021_2924_1_469 P r)

theorem ec53021_2924_1_482 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2924_1_370 P r) (ec53021_2924_1_99 P) ec53021_2924_1_205 → @Eq.{1} Real (ec53021_2924_1_99 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 20) (ec53021_2924_1_24 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2924_1_370 P r) (Nat.add ec53021_2924_1_198 ec53021_2924_1_205) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_377 P r (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 20) (ec53021_2924_1_24 P)) (ec53021_2924_1_99 P) ec53021_2924_1_198 ec53021_2924_1_205 (ec53021_2924_1_472 P r)

theorem ec53021_2924_1_483 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2924_1_370 P r) (ec53021_2924_1_100 P) ec53021_2924_1_208 → @Eq.{1} Real (ec53021_2924_1_100 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 200) (ec53021_2924_1_24 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2924_1_370 P r) (Nat.add ec53021_2924_1_199 ec53021_2924_1_208) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_377 P r (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 200) (ec53021_2924_1_24 P)) (ec53021_2924_1_100 P) ec53021_2924_1_199 ec53021_2924_1_208 (ec53021_2924_1_471 P r)

theorem ec53021_2924_1_484 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2924_1_370 P r) (ec53021_2924_1_47 P) ec53021_2924_1_200 → @Eq.{1} Real (ec53021_2924_1_102 P) (ec53021_2924_1_47 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2924_1_370 P r) (Nat.add ec53021_2924_1_192 ec53021_2924_1_200) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_375 P r (ec53021_2924_1_102 P) (ec53021_2924_1_47 P) ec53021_2924_1_192 ec53021_2924_1_200 (ec53021_2924_1_474 P r)

theorem ec53021_2924_1_485 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2924_1_370 P r) ec53021_2924_1_14 ec53021_2924_1_231 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2924_1_370 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_2924_1_102 P) ec53021_2924_1_14) (Nat.add ec53021_2924_1_191 ec53021_2924_1_231) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_380 P r (ec53021_2924_1_102 P) ec53021_2924_1_14 ec53021_2924_1_191 ec53021_2924_1_231 (ec53021_2924_1_473 P r)

theorem ec53021_2924_1_486 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2924_1_339 P r) (Nat.add ec53021_2924_1_256 ec53021_2924_1_312) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_344 P r ec53021_2924_1_256 ec53021_2924_1_312 Bool.false Bool.false (ec53021_2924_1_343 P r ec53021_2924_1_250 Bool.false (nat_lit 63) (ec53021_2924_1_348 P r (ec53021_2924_1_47 P) (ec53021_2924_1_102 P) ec53021_2924_1_164 ec53021_2924_1_149 (ec53021_2924_1_345 P r (ec53021_2924_1_24 P) ec53021_2924_1_156 (nat_lit 214) (ec53021_2924_1_340 P r ec53021_2924_1_82 (ec53021_2924_1_24 P) (ec53021_2924_1_303 P r) (ec53021_2924_1_396 P r))) (ec53021_2924_1_341 P r ec53021_2924_1_79 (ec53021_2924_1_102 P) (ec53021_2924_1_276 P r) (ec53021_2924_1_398 P r)) (ec53021_2924_1_76 P))) (ec53021_2924_1_431 P r)

theorem ec53021_2924_1_487 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2924_1_370 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec53021_2924_1_15)) (Nat.mul (nat_lit 6) ec53021_2924_1_182) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_382 P r ec53021_2924_1_15 ec53021_2924_1_182 (nat_lit 6) (ec53021_2924_1_478 P r)

theorem ec53021_2924_1_488 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2924_1_370 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec53021_2924_1_15) (Nat.mul (nat_lit 256) ec53021_2924_1_183) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_379 P r ec53021_2924_1_15 ec53021_2924_1_183 (nat_lit 256) (ec53021_2924_1_480 P r)

theorem ec53021_2924_1_489 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 202000) ec53021_2924_1_145 (ec53021_2924_1_367 P r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53021_2924_1_98) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_2924_1_145 ec53021_2924_1_46) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_371 P r ec53021_2924_1_46 ec53021_2924_1_98 ec53021_2924_1_128 (ec53021_2924_1_479 P r)

theorem ec53021_2924_1_490 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 202000) ec53021_2924_1_145 (ec53021_2924_1_367 P r)) ec53021_2924_1_98 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_2924_1_145 ec53021_2924_1_46) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_369 P r ec53021_2924_1_46 ec53021_2924_1_98 ec53021_2924_1_128 (ec53021_2924_1_479 P r)

theorem ec53021_2924_1_491 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 202000) ec53021_2924_1_145 (ec53021_2924_1_367 P r) ec53021_2924_1_46 ec53021_2924_1_128 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_368 P r ec53021_2924_1_46 ec53021_2924_1_98 ec53021_2924_1_128 (ec53021_2924_1_479 P r)

theorem ec53021_2924_1_492 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 202000) ec53021_2924_1_145 (ec53021_2924_1_367 P r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53021_2924_1_19) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_2924_1_145 ec53021_2924_1_28) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_371 P r ec53021_2924_1_28 ec53021_2924_1_19 ec53021_2924_1_93 (ec53021_2924_1_491 P r)

theorem ec53021_2924_1_493 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 202000) ec53021_2924_1_145 (ec53021_2924_1_367 P r)) ec53021_2924_1_19 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_2924_1_145 ec53021_2924_1_28) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_369 P r ec53021_2924_1_28 ec53021_2924_1_19 ec53021_2924_1_93 (ec53021_2924_1_491 P r)

theorem ec53021_2924_1_494 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 202000) ec53021_2924_1_145 (ec53021_2924_1_367 P r) ec53021_2924_1_28 ec53021_2924_1_93 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_368 P r ec53021_2924_1_28 ec53021_2924_1_19 ec53021_2924_1_93 (ec53021_2924_1_491 P r)

theorem ec53021_2924_1_495 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2924_1_370 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec53021_2924_1_98)) (Nat.mul (nat_lit 594) ec53021_2924_1_175) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_382 P r ec53021_2924_1_98 ec53021_2924_1_175 (nat_lit 594) (ec53021_2924_1_489 P r)

theorem ec53021_2924_1_496 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2924_1_370 P r) ec53021_2924_1_19 ec53021_2924_1_162 → @Eq.{1} Real ec53021_2924_1_19 ec53021_2924_1_34 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2924_1_370 P r) (Nat.add ec53021_2924_1_193 ec53021_2924_1_162) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_377 P r ec53021_2924_1_34 ec53021_2924_1_19 ec53021_2924_1_193 ec53021_2924_1_162 (ec53021_2924_1_487 P r)

theorem ec53021_2924_1_497 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2924_1_370 P r) ec53021_2924_1_14 ec53021_2924_1_231 → @Eq.{1} Real ec53021_2924_1_14 ec53021_2924_1_98 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2924_1_370 P r) (Nat.add ec53021_2924_1_175 ec53021_2924_1_231) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_377 P r ec53021_2924_1_98 ec53021_2924_1_14 ec53021_2924_1_175 ec53021_2924_1_231 (ec53021_2924_1_489 P r)

theorem ec53021_2924_1_498 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 202000) ec53021_2924_1_145 (ec53021_2924_1_367 P r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53021_2924_1_17) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_2924_1_145 ec53021_2924_1_3) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_371 P r ec53021_2924_1_3 ec53021_2924_1_17 ec53021_2924_1_62 (ec53021_2924_1_494 P r)

theorem ec53021_2924_1_499 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 202000) ec53021_2924_1_145 (ec53021_2924_1_367 P r) ec53021_2924_1_3 ec53021_2924_1_62 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_368 P r ec53021_2924_1_3 ec53021_2924_1_17 ec53021_2924_1_62 (ec53021_2924_1_494 P r)

theorem ec53021_2924_1_500 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 202000) ec53021_2924_1_145 (ec53021_2924_1_367 P r)) ec53021_2924_1_17 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_2924_1_145 ec53021_2924_1_3) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_369 P r ec53021_2924_1_3 ec53021_2924_1_17 ec53021_2924_1_62 (ec53021_2924_1_494 P r)

theorem ec53021_2924_1_501 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2924_1_370 P r) ec53021_2924_1_40 ec53021_2924_1_190 → @LE.le.{0} Real Real.instLE ec53021_2924_1_106 ec53021_2924_1_40 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2924_1_370 P r) (Nat.add ec53021_2924_1_185 ec53021_2924_1_190) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_376 P r ec53021_2924_1_106 ec53021_2924_1_40 ec53021_2924_1_185 ec53021_2924_1_190 (ec53021_2924_1_495 P r)

theorem ec53021_2924_1_502 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 202000) ec53021_2924_1_145 (ec53021_2924_1_367 P r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53021_2924_1_33) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_2924_1_145 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_371 P r (nat_lit 1) ec53021_2924_1_33 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 202000)) (ec53021_2924_1_499 P r)

theorem ec53021_2924_1_503 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 202000) ec53021_2924_1_145 (ec53021_2924_1_367 P r)) ec53021_2924_1_33 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_2924_1_145 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_369 P r (nat_lit 1) ec53021_2924_1_33 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 202000)) (ec53021_2924_1_499 P r)

theorem ec53021_2924_1_504 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2924_1_370 P r) ec53021_2924_1_120 ec53021_2924_1_233 → @Eq.{1} Real ec53021_2924_1_120 ec53021_2924_1_17 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2924_1_370 P r) (Nat.add ec53021_2924_1_159 ec53021_2924_1_233) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_377 P r ec53021_2924_1_17 ec53021_2924_1_120 ec53021_2924_1_159 ec53021_2924_1_233 (ec53021_2924_1_498 P r)

theorem ec53021_2924_1_505 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2924_1_370 P r) ec53021_2924_1_98 ec53021_2924_1_172 → @Eq.{1} Real ec53021_2924_1_98 ec53021_2924_1_33 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2924_1_370 P r) (Nat.add ec53021_2924_1_154 ec53021_2924_1_172) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_377 P r ec53021_2924_1_33 ec53021_2924_1_98 ec53021_2924_1_154 ec53021_2924_1_172 (ec53021_2924_1_502 P r)

theorem ec53021_2924_1_506 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2924_1_370 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_2924_1_189 P) (ec53021_2924_1_22 P r)) (Nat.add ec53021_2924_1_213 ec53021_2924_1_216) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_432 P r (ec53021_2924_1_424 P r)

theorem ec53021_2924_1_507 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53021_2924_1_33 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2924_1_370 P r) (Nat.add (nat_lit 0) ec53021_2924_1_152) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_373 P r OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53021_2924_1_33 (nat_lit 0) ec53021_2924_1_152 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec53021_2924_1_370 P r)) (ec53021_2924_1_503 P r)

theorem ec53021_2924_1_508 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2924_1_370 P r) (Nat.add (nat_lit 0) ec53021_2924_1_152) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_507 P r OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

theorem ec53021_2924_1_509 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2924_1_370 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_2924_1_102 P) ec53021_2924_1_14) (Nat.add ec53021_2924_1_191 ec53021_2924_1_231) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_485 P r (ec53021_2924_1_410 P r)

theorem ec53021_2924_1_510 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @LE.le.{0} Real Real.instLE (ec53021_2924_1_45 P) (ec53021_2924_1_24 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2924_1_370 P r) (Nat.add ec53021_2924_1_225 ec53021_2924_1_197) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_376 P r (ec53021_2924_1_45 P) (ec53021_2924_1_24 P) ec53021_2924_1_225 ec53021_2924_1_197 (ec53021_2924_1_371 P r ec53021_2924_1_127 (ec53021_2924_1_45 P) (ec53021_2924_1_360 P r) (ec53021_2924_1_409 P r)) (ec53021_2924_1_462 P r)

theorem ec53021_2924_1_511 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2924_1_370 P r) (Nat.mul (Nat.succ (nat_lit 7265)) ec53021_2924_1_158) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_381 P r ec53021_2924_1_158 Bool.true (nat_lit 7265) (ec53021_2924_1_508 P r)

theorem ec53021_2924_1_512 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @Eq.{1} Real ec53021_2924_1_14 ec53021_2924_1_98 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2924_1_370 P r) (Nat.add ec53021_2924_1_175 ec53021_2924_1_231) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_497 P r (ec53021_2924_1_410 P r)

theorem ec53021_2924_1_513 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2924_1_370 P r) (Nat.add ec53021_2924_1_175 ec53021_2924_1_231) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_512 P r (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true)

theorem ec53021_2924_1_514 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2924_1_370 P r) (Nat.add ec53021_2924_1_225 ec53021_2924_1_197) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_510 P r (ec53021_2924_1_391 P)

theorem ec53021_2924_1_515 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @Eq.{1} Real ec53021_2924_1_120 ec53021_2924_1_17 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2924_1_370 P r) (Nat.add ec53021_2924_1_159 ec53021_2924_1_233) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_504 P r (ec53021_2924_1_369 P r ec53021_2924_1_138 ec53021_2924_1_120 (ec53021_2924_1_363 P r) (ec53021_2924_1_397 P r))

theorem ec53021_2924_1_516 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2924_1_370 P r) (Nat.add ec53021_2924_1_159 ec53021_2924_1_233) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_515 P r ec53021_2924_1_194

theorem ec53021_2924_1_517 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2924_1_370 P r) (Nat.mul (Nat.succ (nat_lit 1919)) ec53021_2924_1_284) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_381 P r ec53021_2924_1_284 Bool.false (nat_lit 1919) (ec53021_2924_1_513 P r)

theorem ec53021_2924_1_518 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2924_1_370 P r) (Nat.mul (Nat.succ (nat_lit 767)) ec53021_2924_1_288) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_381 P r ec53021_2924_1_288 Bool.false (nat_lit 767) (ec53021_2924_1_514 P r)

theorem ec53021_2924_1_519 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2924_1_370 P r) (Nat.mul (Nat.succ (nat_lit 383)) ec53021_2924_1_282) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_381 P r ec53021_2924_1_282 Bool.false (nat_lit 383) (ec53021_2924_1_516 P r)

theorem ec53021_2924_1_520 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2924_1_370 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec53021_2924_1_39 ec53021_2924_1_19)) (Nat.add ec53021_2924_1_235 ec53021_2924_1_165) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_374 P r ec53021_2924_1_39 ec53021_2924_1_19 ec53021_2924_1_235 ec53021_2924_1_165 (ec53021_2924_1_382 P r ec53021_2924_1_14 ec53021_2924_1_228 (nat_lit 6) (ec53021_2924_1_371 P r ec53021_2924_1_132 ec53021_2924_1_14 (ec53021_2924_1_361 P r) (ec53021_2924_1_403 P r))) (ec53021_2924_1_492 P r)

theorem ec53021_2924_1_521 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @Eq.{1} Real (ec53021_2924_1_181 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_2924_1_102 P) ec53021_2924_1_14) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2924_1_370 P r) (Nat.add ec53021_2924_1_241 ec53021_2924_1_289) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_375 P r (ec53021_2924_1_181 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_2924_1_102 P) ec53021_2924_1_14) ec53021_2924_1_241 ec53021_2924_1_289 (ec53021_2924_1_371 P r ec53021_2924_1_142 (ec53021_2924_1_181 P) (ec53021_2924_1_366 P r) (ec53021_2924_1_372 P r)) (ec53021_2924_1_509 P r)

theorem ec53021_2924_1_522 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2924_1_370 P r) ec53021_2924_1_286 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2924_1_370 P r) (Nat.add ec53021_2924_1_287 ec53021_2924_1_286) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_378 P r ec53021_2924_1_287 ec53021_2924_1_286 Bool.false Bool.false (ec53021_2924_1_517 P r)

theorem ec53021_2924_1_523 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2924_1_370 P r) ec53021_2924_1_17 ec53021_2924_1_160 → @Eq.{1} Real ec53021_2924_1_17 ec53021_2924_1_64 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2924_1_370 P r) (Nat.add ec53021_2924_1_285 ec53021_2924_1_160) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_377 P r ec53021_2924_1_64 ec53021_2924_1_17 ec53021_2924_1_285 ec53021_2924_1_160 (ec53021_2924_1_520 P r)

theorem ec53021_2924_1_524 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2924_1_370 P r) (Nat.add ec53021_2924_1_241 ec53021_2924_1_289) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_521 P r ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.true (ec53021_2924_1_169 P) (ec53021_2924_1_92 P) Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec53021_2924_1_86 (ec53021_2924_1_92 P) Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2))) (@Eq.refl.{1} Bool Bool.true)).1 (ec53021_2924_1_392 P))

theorem ec53021_2924_1_525 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2924_1_370 P r) (Nat.mul (Nat.succ (nat_lit 127)) ec53021_2924_1_319) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_381 P r ec53021_2924_1_319 Bool.false (nat_lit 127) (ec53021_2924_1_524 P r)

theorem ec53021_2924_1_526 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @LT.lt.{0} Real Real.instLT (ec53021_2924_1_184 P) (ec53021_2924_1_209 P r) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2924_1_370 P r) (Nat.add ec53021_2924_1_201 ec53021_2924_1_211) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_465 P r (ec53021_2924_1_436 P r)

theorem ec53021_2924_1_527 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2924_1_370 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_2924_1_99 P) (ec53021_2924_1_100 P))) (Nat.add ec53021_2924_1_204 ec53021_2924_1_207) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_456 P r (ec53021_2924_1_441 P r)

theorem ec53021_2924_1_528 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2924_1_370 P r) (ec53021_2924_1_184 P) ec53021_2924_1_202 → @Eq.{1} Real (ec53021_2924_1_184 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_2924_1_99 P) (ec53021_2924_1_100 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2924_1_370 P r) (Nat.add ec53021_2924_1_280 ec53021_2924_1_202) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_377 P r (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_2924_1_99 P) (ec53021_2924_1_100 P)) (ec53021_2924_1_184 P) ec53021_2924_1_280 ec53021_2924_1_202 (ec53021_2924_1_527 P r)

theorem ec53021_2924_1_529 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @Eq.{1} Real (ec53021_2924_1_189 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_2924_1_109 P) ec53021_2924_1_16) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2924_1_370 P r) (Nat.add ec53021_2924_1_214 ec53021_2924_1_294) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_434 P r (ec53021_2924_1_476 P r)

theorem ec53021_2924_1_530 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2924_1_370 P r) ec53021_2924_1_334 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2924_1_370 P r) (Nat.add ec53021_2924_1_321 ec53021_2924_1_334) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_378 P r ec53021_2924_1_321 ec53021_2924_1_334 Bool.false Bool.true (ec53021_2924_1_525 P r)

theorem ec53021_2924_1_531 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2924_1_339 P r) (Nat.add ec53021_2924_1_313 ec53021_2924_1_307) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_449 P r (ec53021_2924_1_464 P r)

theorem ec53021_2924_1_532 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2924_1_370 P r) (Nat.add ec53021_2924_1_214 ec53021_2924_1_294) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_529 P r ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.true (ec53021_2924_1_178 P) (ec53021_2924_1_104 P) Bool.false (nat_lit 4) (nat_lit 1) (ec53021_2924_1_171 P) (@Eq.refl.{1} Bool Bool.true)).1 ((ec53021_2924_1_81 P).1 (ec53021_2924_1_388 P)))

theorem ec53021_2924_1_533 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @Eq.{1} Real (ec53021_2924_1_100 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 200) (ec53021_2924_1_24 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2924_1_370 P r) (Nat.add ec53021_2924_1_199 ec53021_2924_1_208) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_483 P r (ec53021_2924_1_442 P r)

theorem ec53021_2924_1_534 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2924_1_370 P r) (Nat.add ec53021_2924_1_199 ec53021_2924_1_208) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_533 P r (ec53021_2924_1_72 P).2.1

theorem ec53021_2924_1_535 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2924_1_370 P r) (Nat.mul (Nat.succ (nat_lit 127)) ec53021_2924_1_318) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_381 P r ec53021_2924_1_318 Bool.false (nat_lit 127) (ec53021_2924_1_532 P r)

theorem ec53021_2924_1_536 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2924_1_370 P r) (Nat.mul (Nat.succ (nat_lit 127)) ec53021_2924_1_277) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_381 P r ec53021_2924_1_277 Bool.false (nat_lit 127) (ec53021_2924_1_534 P r)

theorem ec53021_2924_1_537 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @Eq.{1} Real (ec53021_2924_1_99 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 20) (ec53021_2924_1_24 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2924_1_370 P r) (Nat.add ec53021_2924_1_198 ec53021_2924_1_205) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_482 P r (ec53021_2924_1_450 P r)

theorem ec53021_2924_1_538 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2924_1_370 P r) (Nat.add ec53021_2924_1_198 ec53021_2924_1_205) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_537 P r (ec53021_2924_1_73 P).2.1

theorem ec53021_2924_1_539 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2924_1_339 P r) (Nat.add ec53021_2924_1_272 ec53021_2924_1_304) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_455 P r (ec53021_2924_1_477 P r)

theorem ec53021_2924_1_540 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2924_1_370 P r) (Nat.mul (Nat.succ (nat_lit 127)) ec53021_2924_1_275) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_381 P r ec53021_2924_1_275 Bool.false (nat_lit 127) (ec53021_2924_1_538 P r)

theorem ec53021_2924_1_541 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2924_1_370 P r) ec53021_2924_1_297 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2924_1_370 P r) (Nat.add ec53021_2924_1_281 ec53021_2924_1_297) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_378 P r ec53021_2924_1_281 ec53021_2924_1_297 Bool.false Bool.false (ec53021_2924_1_536 P r)

theorem ec53021_2924_1_542 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2924_1_339 P r) ec53021_2924_1_349 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2924_1_339 P r) (Nat.add ec53021_2924_1_329 ec53021_2924_1_349) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_344 P r ec53021_2924_1_329 ec53021_2924_1_349 Bool.false Bool.false (ec53021_2924_1_539 P r)

theorem ec53021_2924_1_543 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @Eq.{1} Real (ec53021_2924_1_102 P) (ec53021_2924_1_47 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2924_1_370 P r) (Nat.add ec53021_2924_1_192 ec53021_2924_1_200) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_484 P r (ec53021_2924_1_470 P r)

theorem ec53021_2924_1_544 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2924_1_370 P r) (Nat.add ec53021_2924_1_192 ec53021_2924_1_200) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_543 P r (ec53021_2924_1_76 P)

theorem ec53021_2924_1_545 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @Eq.{1} Real (ec53021_2924_1_209 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_2924_1_189 P) (ec53021_2924_1_22 P r)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2924_1_370 P r) (Nat.add ec53021_2924_1_210 ec53021_2924_1_291) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_443 P r (ec53021_2924_1_506 P r)

theorem ec53021_2924_1_546 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2924_1_370 P r) (Nat.mul (Nat.succ (nat_lit 127)) ec53021_2924_1_271) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_381 P r ec53021_2924_1_271 Bool.false (nat_lit 127) (ec53021_2924_1_544 P r)

theorem ec53021_2924_1_547 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2924_1_370 P r) ec53021_2924_1_278 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2924_1_370 P r) (Nat.add ec53021_2924_1_273 ec53021_2924_1_278) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_378 P r ec53021_2924_1_273 ec53021_2924_1_278 Bool.false Bool.false (ec53021_2924_1_546 P r)

theorem ec53021_2924_1_548 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @Eq.{1} Real ec53021_2924_1_19 ec53021_2924_1_34 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2924_1_370 P r) (Nat.add ec53021_2924_1_193 ec53021_2924_1_162) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_496 P r (ec53021_2924_1_493 P r)

theorem ec53021_2924_1_549 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2924_1_370 P r) (Nat.add ec53021_2924_1_193 ec53021_2924_1_162) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_548 P r ec53021_2924_1_50

theorem ec53021_2924_1_550 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @LE.le.{0} Real Real.instLE ec53021_2924_1_106 ec53021_2924_1_40 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2924_1_370 P r) (Nat.add ec53021_2924_1_185 ec53021_2924_1_190) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_501 P r (ec53021_2924_1_488 P r)

theorem ec53021_2924_1_551 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2924_1_370 P r) (Nat.add ec53021_2924_1_185 ec53021_2924_1_190) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_550 P r ec53021_2924_1_69

theorem ec53021_2924_1_552 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2924_1_370 P r) (Nat.add ec53021_2924_1_302 ec53021_2924_1_290) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_447 P r (ec53021_2924_1_518 P r)

theorem ec53021_2924_1_553 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2924_1_370 P r) (Nat.mul (Nat.succ (nat_lit 383)) ec53021_2924_1_262) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_381 P r ec53021_2924_1_262 Bool.false (nat_lit 383) (ec53021_2924_1_549 P r)

theorem ec53021_2924_1_554 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2924_1_370 P r) (Nat.mul (Nat.succ (nat_lit 8)) ec53021_2924_1_268) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_381 P r ec53021_2924_1_268 Bool.false (nat_lit 8) (ec53021_2924_1_551 P r)

theorem ec53021_2924_1_555 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @Eq.{1} Real ec53021_2924_1_98 ec53021_2924_1_33 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2924_1_370 P r) (Nat.add ec53021_2924_1_154 ec53021_2924_1_172) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_505 P r (ec53021_2924_1_490 P r)

theorem ec53021_2924_1_556 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2924_1_370 P r) (Nat.add ec53021_2924_1_154 ec53021_2924_1_172) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_555 P r ec53021_2924_1_131

theorem ec53021_2924_1_557 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2924_1_370 P r) ec53021_2924_1_332 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2924_1_370 P r) (Nat.add ec53021_2924_1_269 ec53021_2924_1_332) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_378 P r ec53021_2924_1_269 ec53021_2924_1_332 Bool.false Bool.false (ec53021_2924_1_554 P r)

theorem ec53021_2924_1_558 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2924_1_370 P r) (Nat.mul (Nat.succ (nat_lit 7265)) ec53021_2924_1_255) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_381 P r ec53021_2924_1_255 Bool.false (nat_lit 7265) (ec53021_2924_1_556 P r)

theorem ec53021_2924_1_559 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2924_1_370 P r) ec53021_2924_1_323 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2924_1_370 P r) (Nat.add ec53021_2924_1_258 ec53021_2924_1_323) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_378 P r ec53021_2924_1_258 ec53021_2924_1_323 Bool.false Bool.false (ec53021_2924_1_558 P r)

theorem ec53021_2924_1_560 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @Eq.{1} Real (ec53021_2924_1_184 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_2924_1_99 P) (ec53021_2924_1_100 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2924_1_370 P r) (Nat.add ec53021_2924_1_280 ec53021_2924_1_202) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_528 P r (ec53021_2924_1_459 P r)

theorem ec53021_2924_1_561 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @Eq.{1} Real ec53021_2924_1_17 ec53021_2924_1_64 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2924_1_370 P r) (Nat.add ec53021_2924_1_285 ec53021_2924_1_160) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_523 P r (ec53021_2924_1_500 P r)

theorem ec53021_2924_1_562 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2924_1_370 P r) (Nat.add ec53021_2924_1_285 ec53021_2924_1_160) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_561 P r ec53021_2924_1_68

theorem ec53021_2924_1_563 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2924_1_370 P r) (Nat.add ec53021_2924_1_280 ec53021_2924_1_202) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_560 P r ((ec53021_2924_1_161 P).2.2.2.2.2.2.1 (ec53021_2924_1_399 P))

theorem ec53021_2924_1_564 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2924_1_370 P r) (Nat.mul (Nat.succ (nat_lit 383)) ec53021_2924_1_305) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_381 P r ec53021_2924_1_305 Bool.false (nat_lit 383) (ec53021_2924_1_562 P r)

theorem ec53021_2924_1_565 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2924_1_370 P r) (Nat.mul (Nat.succ (nat_lit 127)) ec53021_2924_1_308) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_381 P r ec53021_2924_1_308 Bool.false (nat_lit 127) (ec53021_2924_1_563 P r)

theorem ec53021_2924_1_566 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2924_1_370 P r) ec53021_2924_1_266 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2924_1_370 P r) (Nat.add ec53021_2924_1_306 ec53021_2924_1_266) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_378 P r ec53021_2924_1_306 ec53021_2924_1_266 Bool.false Bool.false (ec53021_2924_1_564 P r)

theorem ec53021_2924_1_567 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2924_1_370 P r) (Nat.add ec53021_2924_1_281 ec53021_2924_1_297) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_541 P r (ec53021_2924_1_481 P r)

theorem ec53021_2924_1_568 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2924_1_370 P r) (Nat.add ec53021_2924_1_287 ec53021_2924_1_286) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_522 P r (ec53021_2924_1_519 P r)

theorem ec53021_2924_1_569 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2924_1_370 P r) ec53021_2924_1_352 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2924_1_370 P r) (Nat.add ec53021_2924_1_328 ec53021_2924_1_352) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_378 P r ec53021_2924_1_328 ec53021_2924_1_352 Bool.false Bool.false (ec53021_2924_1_567 P r)

theorem ec53021_2924_1_570 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2924_1_339 P r) (Nat.add ec53021_2924_1_329 ec53021_2924_1_349) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_542 P r (ec53021_2924_1_531 P r)

theorem ec53021_2924_1_571 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2924_1_370 P r) (Nat.add ec53021_2924_1_301 ec53021_2924_1_325) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_466 P r (ec53021_2924_1_568 P r)

theorem ec53021_2924_1_572 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2924_1_370 P r) (Nat.add ec53021_2924_1_273 ec53021_2924_1_278) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_547 P r (ec53021_2924_1_540 P r)

theorem ec53021_2924_1_573 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2924_1_370 P r) (Nat.add ec53021_2924_1_269 ec53021_2924_1_332) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_557 P r (ec53021_2924_1_552 P r)

theorem ec53021_2924_1_574 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2924_1_370 P r) (Nat.add ec53021_2924_1_306 ec53021_2924_1_266) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_566 P r (ec53021_2924_1_553 P r)

theorem ec53021_2924_1_575 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2924_1_370 P r) ec53021_2924_1_351 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2924_1_370 P r) (Nat.add ec53021_2924_1_330 ec53021_2924_1_351) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_378 P r ec53021_2924_1_330 ec53021_2924_1_351 Bool.false Bool.false (ec53021_2924_1_574 P r)

theorem ec53021_2924_1_576 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2924_1_339 P r) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2924_1_339 P r) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2924_1_339 P r) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_344 P r

theorem ec53021_2924_1_579 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), Not (@LE.le.{0} Real Real.instLE (ec53021_2924_1_101 P) (ec53021_2924_1_12 P r)) → False :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (h : Not (@LE.le.{0} Real Real.instLE (ec53021_2924_1_101 P) (ec53021_2924_1_12 P r))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 3058736) ec53021_2924_1_113 (ec53021_2924_1_335 P r) (Nat.add ec53021_2924_1_355 ec53021_2924_1_362) (ec53021_2924_1_576 P r ec53021_2924_1_355 ec53021_2924_1_362 Bool.true Bool.false (ec53021_2924_1_576 P r ec53021_2924_1_311 ec53021_2924_1_331 Bool.true Bool.false (ec53021_2924_1_576 P r ec53021_2924_1_242 ec53021_2924_1_265 Bool.true Bool.true (ec53021_2924_1_343 P r ec53021_2924_1_236 Bool.true (nat_lit 63) (ec53021_2924_1_342 P r (ec53021_2924_1_578 P r) (ec53021_2924_1_110 P) ec53021_2924_1_121 ec53021_2924_1_166 (ec53021_2924_1_340 P r ec53021_2924_1_9 (ec53021_2924_1_578 P r) ec53021_2924_1_58 (ec53021_2924_1_407 P r)) (ec53021_2924_1_341 P r ec53021_2924_1_90 (ec53021_2924_1_110 P) (ec53021_2924_1_310 P r) (ec53021_2924_1_394 P r)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.true (ec53021_2924_1_577 P r) (ec53021_2924_1_101 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec53021_2924_1_101 P) (ec53021_2924_1_577 P r) h) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53021_2924_1_92 P) (ec53021_2924_1_577 P r) (ec53021_2924_1_392 P) (ec53021_2924_1_2 P r))))) (ec53021_2924_1_467 P r)) (ec53021_2924_1_486 P r)) (ec53021_2924_1_570 P r)) (@Eq.refl.{1} Bool Bool.true)

theorem ec53021_2924_1_580 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @LE.le.{0} Real Real.instLE (ec53021_2924_1_101 P) (ec53021_2924_1_12 P r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ @Classical.byContradiction (@LE.le.{0} Real Real.instLE (ec53021_2924_1_101 P) (ec53021_2924_1_12 P r)) (ec53021_2924_1_579 P r)

theorem ec53021_2924_1_581 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @LE.le.{0} Real Real.instLE (Real.log (@Nat.cast.{0} Real Real.instNatCast (@Fintype.card.{0} (OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ec53021_2924_1_12 P r)) (@OAI.NumberTheory.ABC.Transport.Box.instFintype (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ec53021_2924_1_12 P r))))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@OfNat.ofNat.{0} Real (nat_lit 4) (@instOfNatAtLeastTwo.{0} Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (@Nat.cast.{0} Real Real.instNatCast (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (ec53021_2924_1_12 P r)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ @OAI.NumberTheory.ABC.Transport.BoxTheorems.log_card OAI.NumberTheory.ABC.Transport.boxTheorems (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ec53021_2924_1_12 P r) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.s_min P) (ec53021_2924_1_580 P r)

theorem ec53021_2924_1_582 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec53021_2924_1_206 P r) (ec53021_2924_1_41 (OAI.NumberTheory.ABC.Scale.cmask (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)) (OAI.NumberTheory.ABC.Scale.B (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))) → @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (Real.log (ec53021_2924_1_1 (@Fintype.card.{0} (OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ec53021_2924_1_12 P r)) (@OAI.NumberTheory.ABC.Transport.Box.instFintype (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ec53021_2924_1_12 P r))))) (ec53021_2924_1_41 (OAI.NumberTheory.ABC.Scale.cmask (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)) (OAI.NumberTheory.ABC.Scale.B (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ @LE.le.trans.{0} Real Real.instPreorder (Real.log (ec53021_2924_1_1 (@Fintype.card.{0} (OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ec53021_2924_1_12 P r)) (@OAI.NumberTheory.ABC.Transport.Box.instFintype (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ec53021_2924_1_12 P r))))) (ec53021_2924_1_206 P r) (ec53021_2924_1_41 (OAI.NumberTheory.ABC.Scale.cmask (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)) (OAI.NumberTheory.ABC.Scale.B (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))) (ec53021_2924_1_581 P r)

theorem ec53021_2924_1_583 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2924_1_370 P r) (Nat.add ec53021_2924_1_258 ec53021_2924_1_323) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_559 P r (ec53021_2924_1_572 P r)

theorem ec53021_2924_1_584 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2924_1_370 P r) (Nat.add ec53021_2924_1_328 ec53021_2924_1_352) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_569 P r (ec53021_2924_1_571 P r)

theorem ec53021_2924_1_585 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2924_1_370 P r) (Nat.add ec53021_2924_1_330 ec53021_2924_1_351) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_575 P r (ec53021_2924_1_573 P r)

theorem ec53021_2924_1_586 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2924_1_370 P r) ec53021_2924_1_384 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2924_1_370 P r) (Nat.add ec53021_2924_1_364 ec53021_2924_1_384) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_378 P r ec53021_2924_1_364 ec53021_2924_1_384 Bool.false Bool.true (ec53021_2924_1_585 P r)

theorem ec53021_2924_1_589 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2924_1_370 P r) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2924_1_370 P r) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_381 P r

theorem ec53021_2924_1_590 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2924_1_370 P r) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2924_1_370 P r) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2924_1_370 P r) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_378 P r

theorem ec53021_2924_1_591 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_2924_1_178 P) → @LE.le.{0} Real Real.instLE (ec53021_2924_1_12 P r) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_2924_1_178 P) (ec53021_2924_1_12 P r)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec53021_2924_1_178 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_2924_1_12 P r) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_2924_1_178 P) (ec53021_2924_1_12 P r)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec53021_2924_1_178 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec53021_2924_1_12 P r) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_2924_1_178 P) (ec53021_2924_1_12 P r))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_2924_1_178 P) → @LE.le.{0} Real Real.instLE (ec53021_2924_1_178 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_2924_1_178 P) (ec53021_2924_1_12 P r)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_2924_1_12 P r) → @LE.le.{0} Real Real.instLE (ec53021_2924_1_12 P r) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_2924_1_178 P) (ec53021_2924_1_12 P r)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_2924_1_178 P) (ec53021_2924_1_12 P r)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_2924_1_178 P) (ec53021_2924_1_12 P r))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53021_2924_1_178 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53021_2924_1_12 P r)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_2924_1_178 P) (ec53021_2924_1_12 P r)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_2924_1_178 P) (ec53021_2924_1_12 P r))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53021_2924_1_178 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53021_2924_1_12 P r))))))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_203 P r

theorem ec53021_2924_1_592 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), Not (@LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec53021_2924_1_206 P r) (ec53021_2924_1_170 P)) → @LT.lt.{0} Real Real.instLT (ec53021_2924_1_170 P) (ec53021_2924_1_587 P r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (h : Not (@LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec53021_2924_1_206 P r) (ec53021_2924_1_170 P))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec53021_2924_1_587 P r) (ec53021_2924_1_170 P) h

theorem ec53021_2924_1_593 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), Not (@LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec53021_2924_1_206 P r) (ec53021_2924_1_170 P)) → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53021_2924_1_587 P r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (h : Not (@LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec53021_2924_1_206 P r) (ec53021_2924_1_170 P))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53021_2924_1_170 P) (ec53021_2924_1_587 P r) ((ec53021_2924_1_161 P).1 (ec53021_2924_1_18 P ec53021_2924_1_26 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 10))).1 (ec53021_2924_1_18 P ec53021_2924_1_23 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 100))).1) (ec53021_2924_1_592 P r h)

theorem ec53021_2924_1_594 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), Not (@LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec53021_2924_1_206 P r) (ec53021_2924_1_170 P)) → False :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (h : Not (@LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec53021_2924_1_206 P r) (ec53021_2924_1_170 P))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 202000) ec53021_2924_1_145 (ec53021_2924_1_367 P r) (Nat.add ec53021_2924_1_386 ec53021_2924_1_395) (ec53021_2924_1_590 P r ec53021_2924_1_386 ec53021_2924_1_395 Bool.true Bool.true (ec53021_2924_1_590 P r ec53021_2924_1_358 ec53021_2924_1_365 Bool.true Bool.false (ec53021_2924_1_590 P r ec53021_2924_1_315 ec53021_2924_1_336 Bool.true Bool.false (ec53021_2924_1_590 P r ec53021_2924_1_299 ec53021_2924_1_168 Bool.false Bool.true (ec53021_2924_1_589 P r ec53021_2924_1_296 Bool.false (nat_lit 127) (ec53021_2924_1_439 P r (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true (ec53021_2924_1_588 P r) (ec53021_2924_1_169 P) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.hub_hi P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec53021_2924_1_588 P r) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53021_2924_1_588 P r) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec53021_2924_1_587 P r) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ((ec53021_2924_1_591 P r).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 20) ec53021_2924_1_27 (ec53021_2924_1_245 P) (Nat.add ec53021_2924_1_75 ec53021_2924_1_88) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53021_2924_1_178 P) (nat_lit 0) (ec53021_2924_1_36 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec53021_2924_1_253 P)) (ec53021_2924_1_252 P (nat_lit 1) (ec53021_2924_1_178 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) (ec53021_2924_1_327 P)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53021_2924_1_253 P) ec53021_2924_1_75 ec53021_2924_1_88 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53021_2924_1_253 P) ec53021_2924_1_61 Bool.false (nat_lit 3) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec53021_2924_1_253 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53021_2924_1_104 P) (nat_lit 0) ec53021_2924_1_57 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec53021_2924_1_253 P)) (ec53021_2924_1_251 P ec53021_2924_1_8 (ec53021_2924_1_104 P) (ec53021_2924_1_196 P) (ec53021_2924_1_254 P)) ((ec53021_2924_1_77 P).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)).1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec53021_2924_1_253 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec53021_2924_1_104 P)) (ec53021_2924_1_178 P) ec53021_2924_1_65 ec53021_2924_1_42 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53021_2924_1_253 P) (ec53021_2924_1_104 P) ec53021_2924_1_54 (nat_lit 4) (ec53021_2924_1_252 P ec53021_2924_1_8 (ec53021_2924_1_104 P) (ec53021_2924_1_196 P) (ec53021_2924_1_254 P))) (ec53021_2924_1_251 P (nat_lit 1) (ec53021_2924_1_178 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) (ec53021_2924_1_327 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec53021_2924_1_178 P) (ec53021_2924_1_104 P) Bool.false (nat_lit 4) (nat_lit 0) (ec53021_2924_1_171 P)))))) (ec53021_2924_1_593 P r h)))))) (ec53021_2924_1_511 P r)) (ec53021_2924_1_583 P r)) (ec53021_2924_1_584 P r)) (ec53021_2924_1_586 P r (ec53021_2924_1_590 P r ec53021_2924_1_353 ec53021_2924_1_357 Bool.false Bool.true (ec53021_2924_1_590 P r ec53021_2924_1_316 ec53021_2924_1_320 Bool.false Bool.false (ec53021_2924_1_589 P r ec53021_2924_1_314 Bool.false (nat_lit 127) (ec53021_2924_1_545 P r ((ec53021_2924_1_591 P r).2.2.2.2.2.1 (ec53021_2924_1_593 P r h)))) (ec53021_2924_1_535 P r)) (ec53021_2924_1_530 P r (ec53021_2924_1_590 P r ec53021_2924_1_283 ec53021_2924_1_309 Bool.true Bool.false (ec53021_2924_1_589 P r ec53021_2924_1_279 Bool.true (nat_lit 127) (ec53021_2924_1_526 P r (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.true (ec53021_2924_1_170 P) (ec53021_2924_1_587 P r) (ec53021_2924_1_592 P r h) (ec53021_2924_1_399 P)))) (ec53021_2924_1_565 P r)))))) (@Eq.refl.{1} Bool Bool.true)

theorem ec53021_2924_1_595 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec53021_2924_1_206 P r) (ec53021_2924_1_170 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ @Classical.byContradiction (@LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec53021_2924_1_206 P r) (ec53021_2924_1_170 P)) (ec53021_2924_1_594 P r)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma size_plus :
    log (Fintype.card (Box P.s r.hub)) ≤ P.σ.cmask * P.σ.B := by
  exact (ec53021_2924_1_582 P r (ec53021_2924_1_595 P r))

end Plan

/-! ## Assembling on common lists -/

/-! ## Invoking the construction at sufficiently large q -/

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end


