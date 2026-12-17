-- Prove2me | Definitions.hex_dd.hex_5a.Def_OAIQ844VE512
-- name    : OAIQ844VE512
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-17T04:11:44.510794+00:00
-- url     : https://prove2.me/theorems/dd5a4b33-076d-5a41-9ec3-ac5e8a2b962e
-- title:
--   Definitions bundle OAIQ844VE512 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 249 declarations of OpenAI's Lean: 128 definitions and 121 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1215`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_131`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_136`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_138`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_151`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_164`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_171`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_176`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_180`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_191`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_194`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_198`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_203`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_207`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_209`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_210`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_212`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_214`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_216`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_217`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_225`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_230`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_231`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_237`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_242`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_243`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_244`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_245`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_246`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_252`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_253`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_255`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_261`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_262`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_265`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_266`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_275`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_278`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_286`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_296` and 88 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Obstruction_HermiteCost`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/HermiteCost.lean), [`EffectiveVojta_Obstruction_PaddedPath`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/PaddedPath.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE502`, `OAIQ844VE504`, `OAIQ844VE506` and `OAIQ844VE507` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE518` and `OAIQ844VE519`.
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
import Definitions.hex_46.hex_78.Def_OAIQ844VE504
import Definitions.hex_a0.hex_09.Def_OAIQ844VE506
import Definitions.hex_fa.hex_3a.Def_OAIQ844VE507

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
@[reducible] noncomputable def ec85815_5526_1_131 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5526_1_117

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_136 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5526_1_106

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_138 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5526_1_106

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_151 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5526_1_117

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_164 :
    Nat :=
  ec85815_5526_1_136 (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_171 :
    Nat :=
  ec85815_5526_1_131 (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_176 :
    Nat :=
  ec85815_5526_1_138 (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_180 :
    Nat :=
  ec85815_5526_1_151 (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_191 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5526_1_155

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_194 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5526_1_155

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_198 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5526_1_184

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_203 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5526_1_158

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_207 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5526_1_181

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_209 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5526_1_158

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_210 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5526_1_181

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_212 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5526_1_186

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_214 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5526_1_186

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_216 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5526_1_168

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_217 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5526_1_184

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_225 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5526_1_168

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_230 :
    Nat :=
  ec85815_5526_1_131 ec85815_5526_1_55

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_231 :
    Nat :=
  ec85815_5526_1_198 (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_237 :
    Nat :=
  ec85815_5526_1_212 (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_242 :
    Nat :=
  ec85815_5526_1_209 (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_243 :
    Nat :=
  ec85815_5526_1_225 (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_244 :
    Nat :=
  ec85815_5526_1_191 (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_245 :
    Nat :=
  ec85815_5526_1_207 (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_246 :
    Nat :=
  Nat.mul (nat_lit 70) ec85815_5526_1_180

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_252 :
    Nat :=
  ec85815_5526_1_151 ec85815_5526_1_55

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_253 :
    Nat :=
  ec85815_5526_1_136 ec85815_5526_1_36

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_255 :
    Nat :=
  ec85815_5526_1_194 (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_261 :
    Nat :=
  ec85815_5526_1_217 (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_262 :
    Nat :=
  Nat.add (nat_lit 0) ec85815_5526_1_164

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_265 :
    Nat :=
  ec85815_5526_1_216 (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_266 :
    Nat :=
  Nat.mul (nat_lit 1000000) ec85815_5526_1_176

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_275 :
    Nat :=
  ec85815_5526_1_203 (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_278 :
    Nat :=
  ec85815_5526_1_210 (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_286 :
    Nat :=
  ec85815_5526_1_214 (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_296 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5526_1_288

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_301 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5526_1_288

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_304 :
    Nat :=
  ec85815_5526_1_225 ec85815_5526_1_56

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_306 :
    Nat :=
  ec85815_5526_1_301 (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_307 :
    Nat :=
  Nat.mul (nat_lit 7) ec85815_5526_1_244

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_309 :
    Nat :=
  Nat.mul (nat_lit 3519) ec85815_5526_1_243

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_320 :
    Nat :=
  ec85815_5526_1_191 ec85815_5526_1_39

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_321 :
    Nat :=
  Nat.mul (nat_lit 100) ec85815_5526_1_230

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_325 :
    Nat :=
  Nat.mul (nat_lit 69) ec85815_5526_1_275

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_333 :
    Nat :=
  ec85815_5526_1_209 ec85815_5526_1_19

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_335 :
    Nat :=
  ec85815_5526_1_203 ec85815_5526_1_19

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_337 :
    Nat :=
  ec85815_5526_1_217 ec85815_5526_1_44

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_338 :
    Nat :=
  ec85815_5526_1_198 ec85815_5526_1_44

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_341 :
    Nat :=
  ec85815_5526_1_212 ec85815_5526_1_22

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_347 :
    Nat :=
  ec85815_5526_1_210 ec85815_5526_1_32

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_350 :
    Nat :=
  Nat.mul (nat_lit 833) ec85815_5526_1_278

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_352 :
    Nat :=
  ec85815_5526_1_207 ec85815_5526_1_32

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_354 :
    Nat :=
  ec85815_5526_1_216 ec85815_5526_1_56

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_358 :
    Nat :=
  ec85815_5526_1_214 ec85815_5526_1_22

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_359 :
    Nat :=
  Nat.mul (nat_lit 69) ec85815_5526_1_237

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_360 :
    Nat :=
  ec85815_5526_1_194 ec85815_5526_1_39

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_363 :
    Nat :=
  ec85815_5526_1_296 (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_371 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 999999)) ec85815_5526_1_262

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_382 :
    Nat :=
  ec85815_5526_1_214 ec85815_5526_1_83

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_384 :
    Nat :=
  Nat.mul (nat_lit 6400) ec85815_5526_1_306

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_387 :
    Nat :=
  Nat.mul (nat_lit 256) ec85815_5526_1_360

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_388 :
    Nat :=
  ec85815_5526_1_210 ec85815_5526_1_105

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_389 :
    Nat :=
  Nat.mul (nat_lit 256) ec85815_5526_1_358

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_394 :
    Nat :=
  ec85815_5526_1_194 ec85815_5526_1_96

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_396 :
    Nat :=
  ec85815_5526_1_191 ec85815_5526_1_96

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_397 :
    Nat :=
  Nat.mul (nat_lit 20493) ec85815_5526_1_338

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_399 :
    Nat :=
  ec85815_5526_1_225 ec85815_5526_1_80

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_401 :
    Nat :=
  ec85815_5526_1_296 ec85815_5526_1_23

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_403 :
    Nat :=
  ec85815_5526_1_198 ec85815_5526_1_90

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_405 :
    Nat :=
  ec85815_5526_1_212 ec85815_5526_1_83

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_409 :
    Nat :=
  ec85815_5526_1_301 ec85815_5526_1_23

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_410 :
    Nat :=
  ec85815_5526_1_209 ec85815_5526_1_111

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_415 :
    Nat :=
  ec85815_5526_1_207 ec85815_5526_1_105

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_419 :
    Nat :=
  ec85815_5526_1_216 ec85815_5526_1_80

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_421 :
    Nat :=
  Nat.mul (nat_lit 100) ec85815_5526_1_333

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_422 :
    Nat :=
  ec85815_5526_1_203 ec85815_5526_1_111

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_423 :
    Nat :=
  ec85815_5526_1_217 ec85815_5526_1_90

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_425 :
    Nat :=
  Nat.mul (nat_lit 512) ec85815_5526_1_352

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_434 :
    Nat :=
  ec85815_5526_1_296 ec85815_5526_1_95

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_438 :
    Nat :=
  Nat.mul (nat_lit 6) ec85815_5526_1_403

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_439 :
    Nat :=
  Nat.mul (nat_lit 300) ec85815_5526_1_399

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_440 :
    Nat :=
  Nat.mul (nat_lit 10) ec85815_5526_1_394

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_442 :
    Nat :=
  ec85815_5526_1_301 ec85815_5526_1_95

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_446 :
    Nat :=
  Nat.mul (nat_lit 594) ec85815_5526_1_405

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_447 :
    Nat :=
  Nat.mul (nat_lit 595) ec85815_5526_1_396

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_449 :
    Nat :=
  Nat.mul (nat_lit 100) ec85815_5526_1_382

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_450 :
    Nat :=
  Nat.mul (nat_lit 69) ec85815_5526_1_401

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_452 :
    Nat :=
  Nat.mul (nat_lit 256) ec85815_5526_1_419

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_455 :
    Nat :=
  Nat.mul (nat_lit 61479) ec85815_5526_1_401

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_456 :
    Nat :=
  Nat.mul (nat_lit 12800) ec85815_5526_1_423

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_463 :
    Nat :=
  ec85815_5526_1_301 ec85815_5526_1_185

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_473 :
    Nat :=
  ec85815_5526_1_296 ec85815_5526_1_185

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_484 :
    Nat :=
  Nat.mul (nat_lit 100) ec85815_5526_1_463

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_486 :
    Nat :=
  Nat.mul (nat_lit 6) ec85815_5526_1_473

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_496 :
    Nat :=
  Nat.add ec85815_5526_1_266 ec85815_5526_1_253

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_566 :
    Nat :=
  Nat.add ec85815_5526_1_425 ec85815_5526_1_350

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_568 :
    Nat :=
  Nat.add ec85815_5526_1_325 ec85815_5526_1_421

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_570 :
    Nat :=
  Nat.add ec85815_5526_1_335 ec85815_5526_1_410

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_573 :
    Nat :=
  Nat.add ec85815_5526_1_438 ec85815_5526_1_261

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_580 :
    Nat :=
  Nat.add ec85815_5526_1_347 ec85815_5526_1_388

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_588 :
    Nat :=
  Nat.add ec85815_5526_1_309 ec85815_5526_1_452

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_590 :
    Nat :=
  Nat.add ec85815_5526_1_440 ec85815_5526_1_307

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_595 :
    Nat :=
  Nat.add ec85815_5526_1_439 ec85815_5526_1_354

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_599 :
    Nat :=
  Nat.add ec85815_5526_1_359 ec85815_5526_1_449

omit hf hc in
theorem ec85815_5526_1_600 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast ec85815_5526_1_535) (@Nat.cast.{0} Real Real.instNatCast (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe ec85815_5526_1_535 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.scale_bounds P).1

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_601 :
    Nat :=
  ec85815_5526_1_43 ec85815_5526_1_580

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_604 :
    Nat :=
  ec85815_5526_1_8 ec85815_5526_1_570

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_605 :
    Nat :=
  ec85815_5526_1_10 ec85815_5526_1_573

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_612 :
    Nat :=
  Nat.add ec85815_5526_1_397 ec85815_5526_1_456

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_618 :
    Nat :=
  Nat.add ec85815_5526_1_446 ec85815_5526_1_389

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_621 :
    Nat :=
  Nat.add ec85815_5526_1_387 ec85815_5526_1_447

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_624 :
    Nat :=
  Nat.add ec85815_5526_1_455 ec85815_5526_1_384

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_629 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 299)) ec85815_5526_1_588

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_630 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 593)) ec85815_5526_1_599

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_631 :
    Nat :=
  ec85815_5526_1_25 ec85815_5526_1_595

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_632 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 594)) ec85815_5526_1_590

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_652 :
    Nat :=
  Nat.add ec85815_5526_1_486 ec85815_5526_1_363

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_657 :
    Nat :=
  ec85815_5526_1_8 ec85815_5526_1_624

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_662 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 5)) ec85815_5526_1_612

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_666 :
    Nat :=
  ec85815_5526_1_11 ec85815_5526_1_621

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_667 :
    Nat :=
  ec85815_5526_1_8 ec85815_5526_1_618

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_700 :
    Nat :=
  Nat.add ec85815_5526_1_450 ec85815_5526_1_484

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_728 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 38399)) ec85815_5526_1_700

omit hf hc in
theorem ec85815_5526_1_746 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 850232) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec85815_5526_1_184 ec85815_5526_1_648 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 850232) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 850232) ec85815_5526_1_184 ec85815_5526_1_648) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5526_1_184 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 850232) ec85815_5526_1_184 ec85815_5526_1_648

omit hf hc in
theorem ec85815_5526_1_747 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7428) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7428) ec85815_5526_1_181 ec85815_5526_1_645 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7428) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7428) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7428) ec85815_5526_1_181 ec85815_5526_1_645) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5526_1_181 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 7428) ec85815_5526_1_181 ec85815_5526_1_645

omit hf hc in
theorem ec85815_5526_1_748 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7428) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7428) ec85815_5526_1_181 ec85815_5526_1_645 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7428) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7428) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7428) ec85815_5526_1_181 ec85815_5526_1_645) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5526_1_181 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 7428) ec85815_5526_1_181 ec85815_5526_1_645

omit hf hc in
theorem ec85815_5526_1_749 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 850232) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec85815_5526_1_184 ec85815_5526_1_648 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 850232) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 850232) ec85815_5526_1_184 ec85815_5526_1_648) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5526_1_184 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 850232) ec85815_5526_1_184 ec85815_5526_1_648

omit hf hc in
theorem ec85815_5526_1_751 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec85815_5526_1_184 ec85815_5526_1_648 ec85815_5526_1_184 ec85815_5526_1_648 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 850232) ec85815_5526_1_184 ec85815_5526_1_648

omit hf hc in
theorem ec85815_5526_1_752 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7428) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7428) ec85815_5526_1_181 ec85815_5526_1_645 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7428) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7428) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7428) ec85815_5526_1_181 ec85815_5526_1_645 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 7428) ec85815_5526_1_181 ec85815_5526_1_645

omit hf hc in
theorem ec85815_5526_1_753 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 850232) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec85815_5526_1_184 ec85815_5526_1_648 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 850232) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec85815_5526_1_184 ec85815_5526_1_648 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 850232) ec85815_5526_1_184 ec85815_5526_1_648

omit hf hc in
theorem ec85815_5526_1_755 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7428) ec85815_5526_1_181 ec85815_5526_1_645 ec85815_5526_1_181 ec85815_5526_1_645 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 7428) ec85815_5526_1_181 ec85815_5526_1_645

omit hf hc in
theorem ec85815_5526_1_765 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec85815_5526_1_754 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec85815_5526_1_754 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec85815_5526_1_754

omit hf hc in
theorem ec85815_5526_1_767 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec85815_5526_1_754 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec85815_5526_1_754 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec85815_5526_1_754

omit hf hc in
theorem ec85815_5526_1_770 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec85815_5526_1_754 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec85815_5526_1_754 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec85815_5526_1_754

omit hf hc in
theorem ec85815_5526_1_771 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec85815_5526_1_745 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec85815_5526_1_745 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec85815_5526_1_745

omit hf hc in
theorem ec85815_5526_1_785 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1056212) ec85815_5526_1_154 (ec85815_5526_1_682 P) ec85815_5526_1_154 (ec85815_5526_1_682 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_282 (ec85815_5526_1_682 P)

omit hf hc in
theorem ec85815_5526_1_787 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1056212) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1056212) ec85815_5526_1_154 (ec85815_5526_1_682 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1056212) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1056212) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1056212) ec85815_5526_1_154 (ec85815_5526_1_682 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5526_1_154 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_279 (ec85815_5526_1_682 P)

omit hf hc in
theorem ec85815_5526_1_794 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1056212) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1056212) ec85815_5526_1_154 (ec85815_5526_1_682 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1056212) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1056212) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1056212) ec85815_5526_1_154 (ec85815_5526_1_682 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_233 (ec85815_5526_1_682 P)

omit hf hc in
theorem ec85815_5526_1_798 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1056212) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1056212) ec85815_5526_1_154 (ec85815_5526_1_682 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1056212) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1056212) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1056212) ec85815_5526_1_154 (ec85815_5526_1_682 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5526_1_154 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_284 (ec85815_5526_1_682 P)

omit hf hc in
theorem ec85815_5526_1_801 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec85815_5526_1_160 (ec85815_5526_1_697 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec85815_5526_1_160 (ec85815_5526_1_697 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5526_1_160 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_277 (ec85815_5526_1_697 P)

omit hf hc in
theorem ec85815_5526_1_802 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec85815_5526_1_160 (ec85815_5526_1_697 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec85815_5526_1_160 (ec85815_5526_1_697 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5526_1_160 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_285 (ec85815_5526_1_697 P)

omit hf hc in
theorem ec85815_5526_1_803 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec85815_5526_1_160 (ec85815_5526_1_697 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec85815_5526_1_160 (ec85815_5526_1_697 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_232 (ec85815_5526_1_697 P)

omit hf hc in
theorem ec85815_5526_1_804 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec85815_5526_1_117 ec85815_5526_1_716 ec85815_5526_1_117 ec85815_5526_1_716 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 680) ec85815_5526_1_117 ec85815_5526_1_716

omit hf hc in
theorem ec85815_5526_1_806 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec85815_5526_1_117 ec85815_5526_1_716 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec85815_5526_1_117 ec85815_5526_1_716) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5526_1_117 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 680) ec85815_5526_1_117 ec85815_5526_1_716

omit hf hc in
theorem ec85815_5526_1_809 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec85815_5526_1_117 ec85815_5526_1_716 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec85815_5526_1_117 ec85815_5526_1_716) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5526_1_117 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 680) ec85815_5526_1_117 ec85815_5526_1_716

omit hf hc in
theorem ec85815_5526_1_813 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec85815_5526_1_160 (ec85815_5526_1_697 P) ec85815_5526_1_160 (ec85815_5526_1_697 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_263 (ec85815_5526_1_697 P)

omit hf hc in
theorem ec85815_5526_1_815 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec85815_5526_1_800 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec85815_5526_1_800 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec85815_5526_1_800

omit hf hc in
theorem ec85815_5526_1_819 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_807 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_807 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec85815_5526_1_807 P)

omit hf hc in
theorem ec85815_5526_1_820 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_807 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_807 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec85815_5526_1_807 P)

omit hf hc in
theorem ec85815_5526_1_825 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec85815_5526_1_800 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec85815_5526_1_800 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec85815_5526_1_800

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_846 :
    Nat :=
  Nat.add ec85815_5526_1_652 ec85815_5526_1_442

omit hf hc in
theorem ec85815_5526_1_852 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec85815_5526_1_106 ec85815_5526_1_758 ec85815_5526_1_106 ec85815_5526_1_758 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4000004) ec85815_5526_1_106 ec85815_5526_1_758

omit hf hc in
theorem ec85815_5526_1_855 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec85815_5526_1_106 ec85815_5526_1_758 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec85815_5526_1_106 ec85815_5526_1_758) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5526_1_106 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4000004) ec85815_5526_1_106 ec85815_5526_1_758

omit hf hc in
theorem ec85815_5526_1_857 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec85815_5526_1_106 ec85815_5526_1_758 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec85815_5526_1_106 ec85815_5526_1_758) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5526_1_106 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4000004) ec85815_5526_1_106 ec85815_5526_1_758

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_878 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 639999)) ec85815_5526_1_846

omit hf hc in
theorem ec85815_5526_1_919 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec85815_5526_1_288 ec85815_5526_1_812 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec85815_5526_1_288 ec85815_5526_1_812 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 55670000) ec85815_5526_1_288 ec85815_5526_1_812

omit hf hc in
theorem ec85815_5526_1_925 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec85815_5526_1_288 ec85815_5526_1_812 ec85815_5526_1_288 ec85815_5526_1_812 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 55670000) ec85815_5526_1_288 ec85815_5526_1_812

omit hf hc in
theorem ec85815_5526_1_931 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec85815_5526_1_288 ec85815_5526_1_812 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55670000) ec85815_5526_1_288 ec85815_5526_1_812) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5526_1_288 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 55670000) ec85815_5526_1_288 ec85815_5526_1_812

omit hf hc in
theorem ec85815_5526_1_932 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec85815_5526_1_288 ec85815_5526_1_812 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55670000) ec85815_5526_1_288 ec85815_5526_1_812) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5526_1_288 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 55670000) ec85815_5526_1_288 ec85815_5526_1_812

omit hf hc in
theorem ec85815_5526_1_934 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec85815_5526_1_922 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec85815_5526_1_922 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec85815_5526_1_922 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec85815_5526_1_922

omit hf hc in
theorem ec85815_5526_1_936 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec85815_5526_1_922 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec85815_5526_1_922 y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec85815_5526_1_922 (Nat.add k l) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec85815_5526_1_922

omit hf hc in
theorem ec85815_5526_1_938 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec85815_5526_1_922 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec85815_5526_1_922 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec85815_5526_1_922

omit hf hc in
theorem ec85815_5526_1_939 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec85815_5526_1_922 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec85815_5526_1_922 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec85815_5526_1_922

omit hf hc in
theorem ec85815_5526_1_944 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec85815_5526_1_922 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec85815_5526_1_922 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec85815_5526_1_922

omit hf hc in
theorem ec85815_5526_1_951 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 50700) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 50700) ec85815_5526_1_155 ec85815_5526_1_850 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50700) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 50700) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 50700) ec85815_5526_1_155 ec85815_5526_1_850) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5526_1_155 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 50700) ec85815_5526_1_155 ec85815_5526_1_850

omit hf hc in
theorem ec85815_5526_1_953 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 50700) ec85815_5526_1_155 ec85815_5526_1_850 ec85815_5526_1_155 ec85815_5526_1_850 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 50700) ec85815_5526_1_155 ec85815_5526_1_850

omit hf hc in
theorem ec85815_5526_1_957 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 50700) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 50700) ec85815_5526_1_155 ec85815_5526_1_850 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50700) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 50700) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 50700) ec85815_5526_1_155 ec85815_5526_1_850 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 50700) ec85815_5526_1_155 ec85815_5526_1_850

omit hf hc in
theorem ec85815_5526_1_958 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec85815_5526_1_158 ec85815_5526_1_854 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec85815_5526_1_158 ec85815_5526_1_854) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5526_1_158 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1076) ec85815_5526_1_158 ec85815_5526_1_854

omit hf hc in
theorem ec85815_5526_1_959 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec85815_5526_1_186 ec85815_5526_1_853 ec85815_5526_1_186 ec85815_5526_1_853 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 503944) ec85815_5526_1_186 ec85815_5526_1_853

omit hf hc in
theorem ec85815_5526_1_962 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 50700) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 50700) ec85815_5526_1_155 ec85815_5526_1_850 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50700) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 50700) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 50700) ec85815_5526_1_155 ec85815_5526_1_850) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5526_1_155 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 50700) ec85815_5526_1_155 ec85815_5526_1_850

omit hf hc in
theorem ec85815_5526_1_965 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec85815_5526_1_158 ec85815_5526_1_854 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec85815_5526_1_158 ec85815_5526_1_854 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1076) ec85815_5526_1_158 ec85815_5526_1_854

omit hf hc in
theorem ec85815_5526_1_967 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec85815_5526_1_158 ec85815_5526_1_854 ec85815_5526_1_158 ec85815_5526_1_854 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1076) ec85815_5526_1_158 ec85815_5526_1_854

omit hf hc in
theorem ec85815_5526_1_968 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec85815_5526_1_158 ec85815_5526_1_854 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec85815_5526_1_158 ec85815_5526_1_854) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5526_1_158 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1076) ec85815_5526_1_158 ec85815_5526_1_854

omit hf hc in
theorem ec85815_5526_1_971 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec85815_5526_1_186 ec85815_5526_1_853 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec85815_5526_1_186 ec85815_5526_1_853) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5526_1_186 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 503944) ec85815_5526_1_186 ec85815_5526_1_853

omit hf hc in
theorem ec85815_5526_1_972 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec85815_5526_1_186 ec85815_5526_1_853 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec85815_5526_1_186 ec85815_5526_1_853) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5526_1_186 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 503944) ec85815_5526_1_186 ec85815_5526_1_853

omit hf hc in
theorem ec85815_5526_1_983 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec85815_5526_1_186 ec85815_5526_1_853 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec85815_5526_1_186 ec85815_5526_1_853 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 503944) ec85815_5526_1_186 ec85815_5526_1_853

omit hf hc in
theorem ec85815_5526_1_984 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec85815_5526_1_964 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec85815_5526_1_964 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec85815_5526_1_964

omit hf hc in
theorem ec85815_5526_1_985 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1056212) ec85815_5526_1_154 (ec85815_5526_1_865 P) ec85815_5526_1_154 (ec85815_5526_1_865 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_282 (ec85815_5526_1_865 P)

omit hf hc in
theorem ec85815_5526_1_987 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec85815_5526_1_964 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec85815_5526_1_964 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec85815_5526_1_964

omit hf hc in
theorem ec85815_5526_1_988 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec85815_5526_1_975 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec85815_5526_1_975 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec85815_5526_1_975

omit hf hc in
theorem ec85815_5526_1_990 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec85815_5526_1_956 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec85815_5526_1_956 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec85815_5526_1_956

omit hf hc in
theorem ec85815_5526_1_992 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1056212) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1056212) ec85815_5526_1_154 (ec85815_5526_1_865 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1056212) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1056212) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1056212) ec85815_5526_1_154 (ec85815_5526_1_865 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5526_1_154 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_284 (ec85815_5526_1_865 P)

omit hf hc in
theorem ec85815_5526_1_994 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec85815_5526_1_956 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec85815_5526_1_956 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec85815_5526_1_956

omit hf hc in
theorem ec85815_5526_1_995 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec85815_5526_1_964 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec85815_5526_1_964 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec85815_5526_1_964

omit hf hc in
theorem ec85815_5526_1_996 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec85815_5526_1_975 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec85815_5526_1_975 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec85815_5526_1_975

omit hf hc in
theorem ec85815_5526_1_997 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1056212) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1056212) ec85815_5526_1_154 (ec85815_5526_1_865 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1056212) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1056212) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1056212) ec85815_5526_1_154 (ec85815_5526_1_865 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_233 (ec85815_5526_1_865 P)

omit hf hc in
theorem ec85815_5526_1_999 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec85815_5526_1_956 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec85815_5526_1_956 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec85815_5526_1_956

omit hf hc in
theorem ec85815_5526_1_1000 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1056212) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1056212) ec85815_5526_1_154 (ec85815_5526_1_865 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1056212) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1056212) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1056212) ec85815_5526_1_154 (ec85815_5526_1_865 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5526_1_154 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_279 (ec85815_5526_1_865 P)

omit hf hc in
theorem ec85815_5526_1_1001 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4531024) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4531024) ec85815_5526_1_168 (ec85815_5526_1_876 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4531024) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4531024) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4531024) ec85815_5526_1_168 (ec85815_5526_1_876 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5526_1_168 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4531024) ec85815_5526_1_168 (ec85815_5526_1_876 P)

omit hf hc in
theorem ec85815_5526_1_1005 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_989 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_989 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec85815_5526_1_989 P)

omit hf hc in
theorem ec85815_5526_1_1007 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4531024) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4531024) ec85815_5526_1_168 (ec85815_5526_1_876 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4531024) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4531024) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4531024) ec85815_5526_1_168 (ec85815_5526_1_876 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5526_1_168 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4531024) ec85815_5526_1_168 (ec85815_5526_1_876 P)

omit hf hc in
theorem ec85815_5526_1_1008 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4531024) ec85815_5526_1_168 (ec85815_5526_1_876 P) ec85815_5526_1_168 (ec85815_5526_1_876 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4531024) ec85815_5526_1_168 (ec85815_5526_1_876 P)

omit hf hc in
theorem ec85815_5526_1_1012 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_989 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_989 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec85815_5526_1_989 P)

omit hf hc in
theorem ec85815_5526_1_1023 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4531024) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4531024) ec85815_5526_1_168 (ec85815_5526_1_876 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4531024) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4531024) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4531024) ec85815_5526_1_168 (ec85815_5526_1_876 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4531024) ec85815_5526_1_168 (ec85815_5526_1_876 P)

omit hf hc in
theorem ec85815_5526_1_1024 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_1020 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_1020 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec85815_5526_1_1020 P)

omit hf hc in
theorem ec85815_5526_1_1025 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1020 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1020 P) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec85815_5526_1_1020 P)

omit hf hc in
theorem ec85815_5526_1_1026 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_1020 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_1020 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec85815_5526_1_1020 P)

omit hf hc in
theorem ec85815_5526_1_1051 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec85815_5526_1_160 ec85815_5526_1_916 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec85815_5526_1_160 ec85815_5526_1_916) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5526_1_160 d) :=
  ec85815_5526_1_285 ec85815_5526_1_916

omit hf hc in
theorem ec85815_5526_1_1054 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec85815_5526_1_160 ec85815_5526_1_916 ec85815_5526_1_160 ec85815_5526_1_916 :=
  ec85815_5526_1_263 ec85815_5526_1_916

omit hf hc in
theorem ec85815_5526_1_1063 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec85815_5526_1_160 ec85815_5526_1_916 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec85815_5526_1_160 ec85815_5526_1_916) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5526_1_160 d) :=
  ec85815_5526_1_277 ec85815_5526_1_916

omit hf hc in
theorem ec85815_5526_1_1070 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec85815_5526_1_160 ec85815_5526_1_916 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec85815_5526_1_160 ec85815_5526_1_916 d t :=
  ec85815_5526_1_232 ec85815_5526_1_916

omit hf hc in
theorem ec85815_5526_1_1073 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec85815_5526_1_1057 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec85815_5526_1_1057 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec85815_5526_1_1057

omit hf hc in
theorem ec85815_5526_1_1077 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec85815_5526_1_1057 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec85815_5526_1_1057 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec85815_5526_1_1057

omit hf hc in
theorem ec85815_5526_1_1096 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec85815_5526_1_160 (ec85815_5526_1_961 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec85815_5526_1_160 (ec85815_5526_1_961 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5526_1_160 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_277 (ec85815_5526_1_961 P)

omit hf hc in
theorem ec85815_5526_1_1098 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec85815_5526_1_160 (ec85815_5526_1_961 P) ec85815_5526_1_160 (ec85815_5526_1_961 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_263 (ec85815_5526_1_961 P)

omit hf hc in
theorem ec85815_5526_1_1099 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec85815_5526_1_160 (ec85815_5526_1_961 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec85815_5526_1_160 (ec85815_5526_1_961 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5526_1_160 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_285 (ec85815_5526_1_961 P)

omit hf hc in
theorem ec85815_5526_1_1100 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec85815_5526_1_160 (ec85815_5526_1_961 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec85815_5526_1_160 (ec85815_5526_1_961 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_232 (ec85815_5526_1_961 P)

omit hf hc in
theorem ec85815_5526_1_1102 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_1093 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_1093 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec85815_5526_1_1093 P)

omit hf hc in
theorem ec85815_5526_1_1110 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_1093 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_1093 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec85815_5526_1_1093 P)

omit hf hc in
theorem ec85815_5526_1_1156 :
    ∀ (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec85815_5526_1_922 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec85815_5526_1_134) ec85815_5526_1_401 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec85815_5526_1_922 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec85815_5526_1_134)) (Nat.mul n ec85815_5526_1_401) :=
  ec85815_5526_1_938 ec85815_5526_1_134 ec85815_5526_1_401

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1215 :
    Nat :=
  Nat.add ec85815_5526_1_657 ec85815_5526_1_878

omit hf hc in
theorem ec85815_5526_1_1248 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 540911616) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 540911616) ec85815_5526_1_283 (ec85815_5526_1_1196 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 540911616) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 540911616) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 540911616) ec85815_5526_1_283 (ec85815_5526_1_1196 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5526_1_283 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 540911616) ec85815_5526_1_283 (ec85815_5526_1_1196 P)

omit hf hc in
theorem ec85815_5526_1_1249 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 540911616) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 540911616) ec85815_5526_1_283 (ec85815_5526_1_1196 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 540911616) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 540911616) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 540911616) ec85815_5526_1_283 (ec85815_5526_1_1196 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 540911616) ec85815_5526_1_283 (ec85815_5526_1_1196 P)

omit hf hc in
theorem ec85815_5526_1_1251 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 540911616) ec85815_5526_1_283 (ec85815_5526_1_1196 P) ec85815_5526_1_283 (ec85815_5526_1_1196 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 540911616) ec85815_5526_1_283 (ec85815_5526_1_1196 P)

omit hf hc in
theorem ec85815_5526_1_1257 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1247 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1247 P) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1247 P) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec85815_5526_1_1247 P)

omit hf hc in
theorem ec85815_5526_1_1261 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_1247 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_1247 P) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1247 P) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec85815_5526_1_1247 P)

omit hf hc in
theorem ec85815_5526_1_1265 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1247 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1247 P) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec85815_5526_1_1247 P)

omit hf hc in
theorem ec85815_5526_1_1356 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 85774360) ec85815_5526_1_257 (ec85815_5526_1_1288 P) ec85815_5526_1_257 (ec85815_5526_1_1288 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 85774360) ec85815_5526_1_257 (ec85815_5526_1_1288 P)

omit hf hc in
theorem ec85815_5526_1_1368 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec85815_5526_1_184 ec85815_5526_1_648 ec85815_5526_1_90 ec85815_5526_1_513 :=
  ec85815_5526_1_753 ec85815_5526_1_90 ec85815_5526_1_66 ec85815_5526_1_513 ec85815_5526_1_751

omit hf hc in
theorem ec85815_5526_1_1370 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7428) ec85815_5526_1_181 ec85815_5526_1_645 ec85815_5526_1_105 ec85815_5526_1_514 :=
  ec85815_5526_1_752 ec85815_5526_1_105 ec85815_5526_1_79 ec85815_5526_1_514 ec85815_5526_1_755

omit hf hc in
theorem ec85815_5526_1_1414 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1056212) ec85815_5526_1_154 (ec85815_5526_1_682 P) ec85815_5526_1_104 (ec85815_5526_1_551 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_794 P ec85815_5526_1_104 (ec85815_5526_1_72 P) (ec85815_5526_1_551 P) (ec85815_5526_1_785 P)

omit hf hc in
theorem ec85815_5526_1_1425 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec85815_5526_1_160 (ec85815_5526_1_697 P) ec85815_5526_1_93 (ec85815_5526_1_539 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_803 P ec85815_5526_1_93 (ec85815_5526_1_103 P) (ec85815_5526_1_539 P) (ec85815_5526_1_813 P)

omit hf hc in
theorem ec85815_5526_1_1429 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec85815_5526_1_117 ec85815_5526_1_716 ec85815_5526_1_55 ec85815_5526_1_328 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 680) ec85815_5526_1_117 ec85815_5526_1_716 ec85815_5526_1_55 ec85815_5526_1_519 ec85815_5526_1_328 ec85815_5526_1_804

omit hf hc in
theorem ec85815_5526_1_1483 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec85815_5526_1_106 ec85815_5526_1_758 ec85815_5526_1_36 ec85815_5526_1_339 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4000004) ec85815_5526_1_106 ec85815_5526_1_758 ec85815_5526_1_36 ec85815_5526_1_581 ec85815_5526_1_339 ec85815_5526_1_852

omit hf hc in
theorem ec85815_5526_1_1525 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec85815_5526_1_288 ec85815_5526_1_812 ec85815_5526_1_185 ec85815_5526_1_641 :=
  ec85815_5526_1_919 ec85815_5526_1_185 ec85815_5526_1_71 ec85815_5526_1_641 ec85815_5526_1_925

omit hf hc in
theorem ec85815_5526_1_1542 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec85815_5526_1_158 ec85815_5526_1_854 ec85815_5526_1_111 ec85815_5526_1_717 :=
  ec85815_5526_1_965 ec85815_5526_1_111 ec85815_5526_1_71 ec85815_5526_1_717 ec85815_5526_1_967

omit hf hc in
theorem ec85815_5526_1_1544 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 50700) ec85815_5526_1_155 ec85815_5526_1_850 ec85815_5526_1_96 ec85815_5526_1_516 :=
  ec85815_5526_1_957 ec85815_5526_1_96 ec85815_5526_1_519 ec85815_5526_1_516 ec85815_5526_1_953

omit hf hc in
theorem ec85815_5526_1_1545 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec85815_5526_1_186 ec85815_5526_1_853 ec85815_5526_1_83 ec85815_5526_1_510 :=
  ec85815_5526_1_983 ec85815_5526_1_83 ec85815_5526_1_519 ec85815_5526_1_510 ec85815_5526_1_959

omit hf hc in
theorem ec85815_5526_1_1548 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1056212) ec85815_5526_1_154 (ec85815_5526_1_865 P) ec85815_5526_1_104 (ec85815_5526_1_731 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_997 P ec85815_5526_1_104 (ec85815_5526_1_72 P) (ec85815_5526_1_731 P) (ec85815_5526_1_985 P)

omit hf hc in
theorem ec85815_5526_1_1557 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4531024) ec85815_5526_1_168 (ec85815_5526_1_876 P) ec85815_5526_1_80 (ec85815_5526_1_730 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_1023 P ec85815_5526_1_80 (ec85815_5526_1_103 P) (ec85815_5526_1_730 P) (ec85815_5526_1_1008 P)

omit hf hc in
theorem ec85815_5526_1_1559 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec85815_5526_1_184 ec85815_5526_1_648 ec85815_5526_1_44 ec85815_5526_1_281 :=
  ec85815_5526_1_753 ec85815_5526_1_44 ec85815_5526_1_134 ec85815_5526_1_281 ec85815_5526_1_1368

omit hf hc in
theorem ec85815_5526_1_1560 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7428) ec85815_5526_1_181 ec85815_5526_1_645 ec85815_5526_1_32 ec85815_5526_1_303 :=
  ec85815_5526_1_752 ec85815_5526_1_32 ec85815_5526_1_66 ec85815_5526_1_303 ec85815_5526_1_1370

omit hf hc in
theorem ec85815_5526_1_1591 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec85815_5526_1_160 ec85815_5526_1_916 ec85815_5526_1_93 ec85815_5526_1_782 :=
  ec85815_5526_1_1070 ec85815_5526_1_93 ec85815_5526_1_65 ec85815_5526_1_782 ec85815_5526_1_1054

omit hf hc in
theorem ec85815_5526_1_1600 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1056212) ec85815_5526_1_154 (ec85815_5526_1_682 P) ec85815_5526_1_45 ec85815_5526_1_340 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_794 P ec85815_5526_1_45 (ec85815_5526_1_167 P) ec85815_5526_1_340 (ec85815_5526_1_1414 P)

omit hf hc in
theorem ec85815_5526_1_1605 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec85815_5526_1_160 (ec85815_5526_1_697 P) ec85815_5526_1_48 ec85815_5526_1_357 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_803 P ec85815_5526_1_48 (ec85815_5526_1_152 P) ec85815_5526_1_357 (ec85815_5526_1_1425 P)

omit hf hc in
theorem ec85815_5526_1_1606 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec85815_5526_1_160 (ec85815_5526_1_961 P) ec85815_5526_1_93 ec85815_5526_1_782 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_1100 P ec85815_5526_1_93 (ec85815_5526_1_152 P) ec85815_5526_1_782 (ec85815_5526_1_1098 P)

omit hf hc in
theorem ec85815_5526_1_1699 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 50700) ec85815_5526_1_155 ec85815_5526_1_850 ec85815_5526_1_39 ec85815_5526_1_323 :=
  ec85815_5526_1_957 ec85815_5526_1_39 ec85815_5526_1_66 ec85815_5526_1_323 ec85815_5526_1_1544

omit hf hc in
theorem ec85815_5526_1_1700 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec85815_5526_1_186 ec85815_5526_1_853 ec85815_5526_1_22 ec85815_5526_1_356 :=
  ec85815_5526_1_983 ec85815_5526_1_22 ec85815_5526_1_66 ec85815_5526_1_356 ec85815_5526_1_1545

omit hf hc in
theorem ec85815_5526_1_1702 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec85815_5526_1_288 ec85815_5526_1_812 ec85815_5526_1_95 ec85815_5526_1_508 :=
  ec85815_5526_1_919 ec85815_5526_1_95 ec85815_5526_1_65 ec85815_5526_1_508 ec85815_5526_1_1525

omit hf hc in
theorem ec85815_5526_1_1721 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec85815_5526_1_158 ec85815_5526_1_854 ec85815_5526_1_19 ec85815_5526_1_316 :=
  ec85815_5526_1_965 ec85815_5526_1_19 ec85815_5526_1_519 ec85815_5526_1_316 ec85815_5526_1_1542

omit hf hc in
theorem ec85815_5526_1_1752 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec85815_5526_1_160 ec85815_5526_1_916 ec85815_5526_1_48 ec85815_5526_1_357 :=
  ec85815_5526_1_1070 ec85815_5526_1_48 ec85815_5526_1_594 ec85815_5526_1_357 ec85815_5526_1_1591

omit hf hc in
theorem ec85815_5526_1_1772 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec85815_5526_1_288 ec85815_5526_1_812 ec85815_5526_1_23 ec85815_5526_1_248 :=
  ec85815_5526_1_919 ec85815_5526_1_23 ec85815_5526_1_134 ec85815_5526_1_248 ec85815_5526_1_1702

omit hf hc in
theorem ec85815_5526_1_1773 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55670000) ec85815_5526_1_288 ec85815_5526_1_812) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec85815_5526_1_134) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5526_1_288 ec85815_5526_1_23) :=
  ec85815_5526_1_931 ec85815_5526_1_23 ec85815_5526_1_134 ec85815_5526_1_248 ec85815_5526_1_1702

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
theorem ec27420_3653_1_360 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec27420_3653_1_58) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec27420_3653_1_10) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_3653_1_230 P) (Nat.add ec27420_3653_1_115 ec27420_3653_1_131) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_3653_1_325 P (ec27420_3653_1_291 P)

omit hy in
theorem ec27420_3653_1_368 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_3653_1_230 P) (Nat.mul (Nat.succ (nat_lit 589823999)) ec27420_3653_1_166) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_3653_1_235 P ec27420_3653_1_166 Bool.false (nat_lit 589823999) (ec27420_3653_1_364 P)

omit hy in
theorem ec27420_3653_1_369 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_3653_1_230 P) ec27420_3653_1_207 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_3653_1_230 P) (Nat.add ec27420_3653_1_169 ec27420_3653_1_207) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_3653_1_238 P ec27420_3653_1_169 ec27420_3653_1_207 Bool.false Bool.false (ec27420_3653_1_368 P)

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end


