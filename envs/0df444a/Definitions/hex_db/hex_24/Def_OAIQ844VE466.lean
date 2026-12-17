-- Prove2me | Definitions.hex_db.hex_24.Def_OAIQ844VE466
-- name    : OAIQ844VE466
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-17T01:10:11.56105+00:00
-- url     : https://prove2.me/theorems/db24938b-3663-5862-8710-fbcc819d3c91
-- title:
--   Definitions bundle OAIQ844VE466 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 152 declarations of OpenAI's Lean: 40 definitions and 112 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_814`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_677`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_685`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_691`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4058_1_167`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4058_1_174`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4058_1_176`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4058_1_178`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4058_1_179`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4058_1_181`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4058_1_183`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4058_1_185`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4058_1_186`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4058_1_187`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4058_1_191`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4058_1_194`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4058_1_195`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4058_1_199`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4058_1_201`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4058_1_204`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4058_1_208`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4058_1_209`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4058_1_212`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4058_1_214`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4058_1_217`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4058_1_221`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4058_1_224`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4058_1_226`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4058_1_237`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4058_1_238`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4058_1_239`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4058_1_241`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4058_1_243`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4058_1_245`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4058_1_247`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4058_1_259`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4058_1_264`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4058_1_268`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4058_1_276`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4058_1_299`.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Obstruction_HermiteCost`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/HermiteCost.lean), [`EffectiveVojta_Obstruction_PaddedPath`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/PaddedPath.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE454`, `OAIQ844VE456` and `OAIQ844VE457` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE474`, `OAIQ844VE475` and `OAIQ844VE476`.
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
import Definitions.hex_44.hex_a8.Def_OAIQ844VE454
import Definitions.hex_5b.hex_1c.Def_OAIQ844VE456
import Definitions.hex_52.hex_c4.Def_OAIQ844VE457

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
@[reducible] noncomputable def ec85815_3236_1_677 :
    Nat :=
  Nat.add ec85815_3236_1_421 ec85815_3236_1_479

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_685 :
    Nat :=
  Nat.add ec85815_3236_1_409 ec85815_3236_1_516

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_691 :
    Nat :=
  ec85815_3236_1_6 ec85815_3236_1_685

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_167 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4058_1_166

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_174 :
    Nat :=
  ec85815_4058_1_167 (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_176 :
    Nat :=
  Nat.add (nat_lit 0) ec85815_4058_1_174

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_178 :
    Nat :=
  ec85815_4058_1_167 ec85815_4058_1_7

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_179 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec85815_4058_1_174

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_181 :
    Nat :=
  ec85815_4058_1_167 ec85815_4058_1_39

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_183 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 3445895949042)) ec85815_4058_1_176

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_185 :
    Nat :=
  ec85815_4058_1_167 ec85815_4058_1_59

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_186 :
    Nat :=
  ec85815_4058_1_167 ec85815_4058_1_82

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_187 :
    Nat :=
  Nat.mul (nat_lit 100) ec85815_4058_1_185

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_191 :
    Nat :=
  ec85815_4058_1_167 ec85815_4058_1_88

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_194 :
    Nat :=
  ec85815_4058_1_167 ec85815_4058_1_94

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_195 :
    Nat :=
  ec85815_4058_1_167 ec85815_4058_1_98

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_199 :
    Nat :=
  ec85815_4058_1_167 ec85815_4058_1_99

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_201 :
    Nat :=
  ec85815_4058_1_167 ec85815_4058_1_106

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_204 :
    Nat :=
  ec85815_4058_1_167 ec85815_4058_1_115

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_208 :
    Nat :=
  ec85815_4058_1_167 ec85815_4058_1_123

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_209 :
    Nat :=
  ec85815_4058_1_167 ec85815_4058_1_126

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_212 :
    Nat :=
  ec85815_4058_1_167 ec85815_4058_1_132

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_214 :
    Nat :=
  ec85815_4058_1_167 ec85815_4058_1_136

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_217 :
    Nat :=
  ec85815_4058_1_167 ec85815_4058_1_143

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_221 :
    Nat :=
  ec85815_4058_1_167 ec85815_4058_1_144

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_224 :
    Nat :=
  ec85815_4058_1_167 ec85815_4058_1_151

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_226 :
    Nat :=
  ec85815_4058_1_167 ec85815_4058_1_154

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_237 :
    Nat :=
  ec85815_4058_1_167 ec85815_4058_1_155

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_238 :
    Nat :=
  ec85815_4058_1_167 ec85815_4058_1_158

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_239 :
    Nat :=
  Nat.mul (nat_lit 5) ec85815_4058_1_237

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_241 :
    Nat :=
  ec85815_4058_1_167 ec85815_4058_1_160

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_243 :
    Nat :=
  Nat.mul (nat_lit 2) ec85815_4058_1_238

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_245 :
    Nat :=
  ec85815_4058_1_167 ec85815_4058_1_161

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_247 :
    Nat :=
  Nat.mul (nat_lit 256) ec85815_4058_1_245

omit hf hc in
theorem ec85815_4058_1_254 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec85815_4058_1_35 (ec85815_4058_1_249 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec85815_4058_1_35 (ec85815_4058_1_249 P C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4058_1_35 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) ec85815_4058_1_35 (ec85815_4058_1_249 P C f)

omit hf hc in
theorem ec85815_4058_1_255 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec85815_4058_1_35 (ec85815_4058_1_249 P C f) ec85815_4058_1_35 (ec85815_4058_1_249 P C f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec85815_4058_1_35 (ec85815_4058_1_249 P C f)

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_259 :
    Nat :=
  Nat.add ec85815_4058_1_199 ec85815_4058_1_179

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_264 :
    Nat :=
  Nat.add ec85815_4058_1_201 ec85815_4058_1_186

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_268 :
    Nat :=
  ec85815_4058_1_15 ec85815_4058_1_264

omit hf hc in
theorem ec85815_4058_1_274 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero f :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec85815_4058_1_147 P) f (ec85815_4058_1_150 P) (ec85815_4058_1_203 P f hf)

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_276 :
    Nat :=
  Nat.add ec85815_4058_1_191 ec85815_4058_1_224

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_299 :
    Nat :=
  Nat.add ec85815_4058_1_243 ec85815_4058_1_245

omit hf hc in
theorem ec85815_4058_1_318 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec85815_4058_1_35 (ec85815_4058_1_249 P C f) ec85815_4058_1_11 (ec85815_4058_1_197 P C f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) ec85815_4058_1_35 (ec85815_4058_1_249 P C f) ec85815_4058_1_11 (ec85815_4058_1_140 P C f) (ec85815_4058_1_197 P C f) (ec85815_4058_1_255 P C f)

omit hf hc in
theorem ec85815_4058_1_347 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 51007404630972) ec85815_4058_1_166 (ec85815_4058_1_346 P f m) ec85815_4058_1_166 (ec85815_4058_1_346 P f m) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 51007404630972) ec85815_4058_1_166 (ec85815_4058_1_346 P f m)

omit hf hc in
theorem ec85815_4058_1_348 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 51007404630972) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 51007404630972) ec85815_4058_1_166 (ec85815_4058_1_346 P f m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51007404630972) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 51007404630972) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 51007404630972) ec85815_4058_1_166 (ec85815_4058_1_346 P f m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4058_1_166 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 51007404630972) ec85815_4058_1_166 (ec85815_4058_1_346 P f m)

omit hf hc in
theorem ec85815_4058_1_350 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 51007404630972) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 51007404630972) ec85815_4058_1_166 (ec85815_4058_1_346 P f m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51007404630972) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 51007404630972) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 51007404630972) ec85815_4058_1_166 (ec85815_4058_1_346 P f m) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 51007404630972) ec85815_4058_1_166 (ec85815_4058_1_346 P f m)

omit hf hc in
theorem ec85815_4058_1_351 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 51007404630972) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 51007404630972) ec85815_4058_1_166 (ec85815_4058_1_346 P f m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51007404630972) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 51007404630972) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 51007404630972) ec85815_4058_1_166 (ec85815_4058_1_346 P f m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4058_1_166 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 51007404630972) ec85815_4058_1_166 (ec85815_4058_1_346 P f m)

omit hf hc in
theorem ec85815_4058_1_352 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4058_1_349 P f m) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4058_1_349 P f m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec85815_4058_1_349 P f m)

omit hf hc in
theorem ec85815_4058_1_353 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4058_1_349 P f m) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4058_1_349 P f m) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4058_1_349 P f m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec85815_4058_1_349 P f m)

omit hf hc in
theorem ec85815_4058_1_354 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4058_1_349 P f m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4058_1_349 P f m) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4058_1_349 P f m) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec85815_4058_1_349 P f m)

omit hf hc in
theorem ec85815_4058_1_355 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4058_1_349 P f m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4058_1_349 P f m) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4058_1_349 P f m) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec85815_4058_1_349 P f m)

omit hf hc in
theorem ec85815_4058_1_356 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4058_1_349 P f m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4058_1_349 P f m) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec85815_4058_1_349 P f m)

omit hf hc in
theorem ec85815_4058_1_357 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4058_1_349 P f m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4058_1_349 P f m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec85815_4058_1_349 P f m)

omit hf hc in
theorem ec85815_4058_1_358 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4058_1_349 P f m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4058_1_349 P f m) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4058_1_349 P f m) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec85815_4058_1_349 P f m)

omit hf hc in
theorem ec85815_4058_1_359 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4058_1_349 P f m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4058_1_349 P f m) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4058_1_349 P f m) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec85815_4058_1_349 P f m)

omit hf hc in
theorem ec85815_4058_1_360 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4058_1_349 P f m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4058_1_349 P f m) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4058_1_349 P f m) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec85815_4058_1_349 P f m)

omit hf hc in
theorem ec85815_4058_1_363 :
    @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec85815_4058_1_127 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4000004) ec85815_4058_1_25 ec85815_4058_1_156 (Nat.add ec85815_4058_1_91 ec85815_4058_1_102) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec85815_4058_1_127 (nat_lit 0) (ec85815_4058_1_47 ec85815_4058_1_3) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec85815_4058_1_169) (ec85815_4058_1_171 ec85815_4058_1_3 ec85815_4058_1_127 ec85815_4058_1_86 ec85815_4058_1_170) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec85815_4058_1_169 ec85815_4058_1_91 ec85815_4058_1_102 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec85815_4058_1_169 ec85815_4058_1_73 Bool.true (nat_lit 999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec85815_4058_1_169 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec85815_4058_1_57 (nat_lit 0) ec85815_4058_1_62 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec85815_4058_1_169) (ec85815_4058_1_172 (nat_lit 1) ec85815_4058_1_57 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec85815_4058_1_272) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec85815_4058_1_169 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) ec85815_4058_1_57) ec85815_4058_1_127 ec85815_4058_1_74 ec85815_4058_1_83 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec85815_4058_1_169 ec85815_4058_1_57 ec85815_4058_1_61 (nat_lit 1000000) (ec85815_4058_1_171 (nat_lit 1) ec85815_4058_1_57 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec85815_4058_1_272)) (ec85815_4058_1_172 ec85815_4058_1_3 ec85815_4058_1_127 ec85815_4058_1_86 ec85815_4058_1_170) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec85815_4058_1_127 ec85815_4058_1_57 Bool.false (nat_lit 1000000) (nat_lit 0) ec85815_4058_1_125)))

omit hf hc in
theorem ec85815_4058_1_366 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 51007404630972) ec85815_4058_1_166 (ec85815_4058_1_346 P f m) ec85815_4058_1_161 (ec85815_4058_1_345 P f m) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_350 P f m ec85815_4058_1_161 ec85815_4058_1_18 (ec85815_4058_1_345 P f m) (ec85815_4058_1_347 P f m)

omit hf hc in
theorem ec85815_4058_1_367 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 51007404630972) ec85815_4058_1_166 (ec85815_4058_1_346 P f m)) ec85815_4058_1_18 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4058_1_166 ec85815_4058_1_161) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_351 P f m ec85815_4058_1_161 ec85815_4058_1_18 (ec85815_4058_1_345 P f m) (ec85815_4058_1_347 P f m)

omit hf hc in
theorem ec85815_4058_1_368 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 51007404630972) ec85815_4058_1_166 (ec85815_4058_1_346 P f m) ec85815_4058_1_160 (ec85815_4058_1_344 P f m) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_350 P f m ec85815_4058_1_160 ec85815_4058_1_19 (ec85815_4058_1_344 P f m) (ec85815_4058_1_366 P f m)

omit hf hc in
theorem ec85815_4058_1_369 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 51007404630972) ec85815_4058_1_166 (ec85815_4058_1_346 P f m) ec85815_4058_1_158 (ec85815_4058_1_342 P f m) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_350 P f m ec85815_4058_1_158 ec85815_4058_1_21 (ec85815_4058_1_342 P f m) (ec85815_4058_1_368 P f m)

omit hf hc in
theorem ec85815_4058_1_370 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 51007404630972) ec85815_4058_1_166 (ec85815_4058_1_346 P f m)) ec85815_4058_1_21 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4058_1_166 ec85815_4058_1_158) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_351 P f m ec85815_4058_1_158 ec85815_4058_1_21 (ec85815_4058_1_342 P f m) (ec85815_4058_1_368 P f m)

omit hf hc in
theorem ec85815_4058_1_371 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 51007404630972) ec85815_4058_1_166 (ec85815_4058_1_346 P f m) ec85815_4058_1_155 (ec85815_4058_1_340 P f m) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_350 P f m ec85815_4058_1_155 (ec85815_4058_1_148 P) (ec85815_4058_1_340 P f m) (ec85815_4058_1_369 P f m)

omit hf hc in
theorem ec85815_4058_1_374 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 51007404630972) ec85815_4058_1_166 (ec85815_4058_1_346 P f m)) (ec85815_4058_1_153 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4058_1_166 ec85815_4058_1_154) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_351 P f m ec85815_4058_1_154 (ec85815_4058_1_153 P) (ec85815_4058_1_338 P f m) (ec85815_4058_1_371 P f m)

omit hf hc in
theorem ec85815_4058_1_375 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 51007404630972) ec85815_4058_1_166 (ec85815_4058_1_346 P f m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_4058_1_153 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4058_1_166 ec85815_4058_1_154) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_348 P f m ec85815_4058_1_154 (ec85815_4058_1_153 P) (ec85815_4058_1_338 P f m) (ec85815_4058_1_371 P f m)

omit hf hc in
theorem ec85815_4058_1_376 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 51007404630972) ec85815_4058_1_166 (ec85815_4058_1_346 P f m) ec85815_4058_1_154 (ec85815_4058_1_338 P f m) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_350 P f m ec85815_4058_1_154 (ec85815_4058_1_153 P) (ec85815_4058_1_338 P f m) (ec85815_4058_1_371 P f m)

omit hf hc in
theorem ec85815_4058_1_379 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 51007404630972) ec85815_4058_1_166 (ec85815_4058_1_346 P f m)) ec85815_4058_1_20 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4058_1_166 ec85815_4058_1_151) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_351 P f m ec85815_4058_1_151 ec85815_4058_1_20 (ec85815_4058_1_337 P f m) (ec85815_4058_1_376 P f m)

omit hf hc in
theorem ec85815_4058_1_380 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 51007404630972) ec85815_4058_1_166 (ec85815_4058_1_346 P f m) ec85815_4058_1_151 (ec85815_4058_1_337 P f m) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_350 P f m ec85815_4058_1_151 ec85815_4058_1_20 (ec85815_4058_1_337 P f m) (ec85815_4058_1_376 P f m)

omit hf hc in
theorem ec85815_4058_1_381 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 51007404630972) ec85815_4058_1_166 (ec85815_4058_1_346 P f m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec85815_4058_1_20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4058_1_166 ec85815_4058_1_151) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_348 P f m ec85815_4058_1_151 ec85815_4058_1_20 (ec85815_4058_1_337 P f m) (ec85815_4058_1_376 P f m)

omit hf hc in
theorem ec85815_4058_1_382 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4058_1_349 P f m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec85815_4058_1_55 ec85815_4058_1_18) (Nat.add ec85815_4058_1_243 ec85815_4058_1_245) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_353 P f m ec85815_4058_1_55 ec85815_4058_1_18 ec85815_4058_1_243 ec85815_4058_1_245 (ec85815_4058_1_352 P f m ec85815_4058_1_21 ec85815_4058_1_238 (nat_lit 2) (ec85815_4058_1_370 P f m)) (ec85815_4058_1_367 P f m)

omit hf hc in
theorem ec85815_4058_1_385 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 51007404630972) ec85815_4058_1_166 (ec85815_4058_1_346 P f m)) (ec85815_4058_1_44 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4058_1_166 ec85815_4058_1_144) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_351 P f m ec85815_4058_1_144 (ec85815_4058_1_44 P) (ec85815_4058_1_336 P f m) (ec85815_4058_1_380 P f m)

omit hf hc in
theorem ec85815_4058_1_386 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 51007404630972) ec85815_4058_1_166 (ec85815_4058_1_346 P f m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_4058_1_44 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4058_1_166 ec85815_4058_1_144) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_348 P f m ec85815_4058_1_144 (ec85815_4058_1_44 P) (ec85815_4058_1_336 P f m) (ec85815_4058_1_380 P f m)

omit hf hc in
theorem ec85815_4058_1_387 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 51007404630972) ec85815_4058_1_166 (ec85815_4058_1_346 P f m) ec85815_4058_1_144 (ec85815_4058_1_336 P f m) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_350 P f m ec85815_4058_1_144 (ec85815_4058_1_44 P) (ec85815_4058_1_336 P f m) (ec85815_4058_1_380 P f m)

omit hf hc in
theorem ec85815_4058_1_390 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 51007404630972) ec85815_4058_1_166 (ec85815_4058_1_346 P f m)) (ec85815_4058_1_120 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4058_1_166 ec85815_4058_1_143) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_351 P f m ec85815_4058_1_143 (ec85815_4058_1_120 P) (ec85815_4058_1_333 P f m) (ec85815_4058_1_387 P f m)

omit hf hc in
theorem ec85815_4058_1_391 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 51007404630972) ec85815_4058_1_166 (ec85815_4058_1_346 P f m) ec85815_4058_1_143 (ec85815_4058_1_333 P f m) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_350 P f m ec85815_4058_1_143 (ec85815_4058_1_120 P) (ec85815_4058_1_333 P f m) (ec85815_4058_1_387 P f m)

omit hf hc in
theorem ec85815_4058_1_392 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 51007404630972) ec85815_4058_1_166 (ec85815_4058_1_346 P f m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_4058_1_120 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4058_1_166 ec85815_4058_1_143) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_348 P f m ec85815_4058_1_143 (ec85815_4058_1_120 P) (ec85815_4058_1_333 P f m) (ec85815_4058_1_387 P f m)

omit hf hc in
theorem ec85815_4058_1_396 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 51007404630972) ec85815_4058_1_166 (ec85815_4058_1_346 P f m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec85815_4058_1_23) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4058_1_166 ec85815_4058_1_136) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_348 P f m ec85815_4058_1_136 ec85815_4058_1_23 (ec85815_4058_1_329 P f m) (ec85815_4058_1_391 P f m)

omit hf hc in
theorem ec85815_4058_1_397 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 51007404630972) ec85815_4058_1_166 (ec85815_4058_1_346 P f m)) ec85815_4058_1_23 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4058_1_166 ec85815_4058_1_136) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_351 P f m ec85815_4058_1_136 ec85815_4058_1_23 (ec85815_4058_1_329 P f m) (ec85815_4058_1_391 P f m)

omit hf hc in
theorem ec85815_4058_1_398 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 51007404630972) ec85815_4058_1_166 (ec85815_4058_1_346 P f m) ec85815_4058_1_136 (ec85815_4058_1_329 P f m) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_350 P f m ec85815_4058_1_136 ec85815_4058_1_23 (ec85815_4058_1_329 P f m) (ec85815_4058_1_391 P f m)

omit hf hc in
theorem ec85815_4058_1_401 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 51007404630972) ec85815_4058_1_166 (ec85815_4058_1_346 P f m)) (ec85815_4058_1_175 f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4058_1_166 ec85815_4058_1_132) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_351 P f m ec85815_4058_1_132 (ec85815_4058_1_175 f) (ec85815_4058_1_328 P f m) (ec85815_4058_1_398 P f m)

omit hf hc in
theorem ec85815_4058_1_402 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 51007404630972) ec85815_4058_1_166 (ec85815_4058_1_346 P f m) ec85815_4058_1_132 (ec85815_4058_1_328 P f m) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_350 P f m ec85815_4058_1_132 (ec85815_4058_1_175 f) (ec85815_4058_1_328 P f m) (ec85815_4058_1_398 P f m)

omit hf hc in
theorem ec85815_4058_1_403 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 51007404630972) ec85815_4058_1_166 (ec85815_4058_1_346 P f m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_4058_1_175 f)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4058_1_166 ec85815_4058_1_132) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_348 P f m ec85815_4058_1_132 (ec85815_4058_1_175 f) (ec85815_4058_1_328 P f m) (ec85815_4058_1_398 P f m)

omit hf hc in
theorem ec85815_4058_1_405 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 51007404630972) ec85815_4058_1_166 (ec85815_4058_1_346 P f m)) (ec85815_4058_1_53 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4058_1_166 ec85815_4058_1_126) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_351 P f m ec85815_4058_1_126 (ec85815_4058_1_53 m) (ec85815_4058_1_324 P f) (ec85815_4058_1_402 P f m)

omit hf hc in
theorem ec85815_4058_1_406 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 51007404630972) ec85815_4058_1_166 (ec85815_4058_1_346 P f m) ec85815_4058_1_126 (ec85815_4058_1_324 P f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_350 P f m ec85815_4058_1_126 (ec85815_4058_1_53 m) (ec85815_4058_1_324 P f) (ec85815_4058_1_402 P f m)

omit hf hc in
theorem ec85815_4058_1_407 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 51007404630972) ec85815_4058_1_166 (ec85815_4058_1_346 P f m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_4058_1_53 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4058_1_166 ec85815_4058_1_126) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_348 P f m ec85815_4058_1_126 (ec85815_4058_1_53 m) (ec85815_4058_1_324 P f) (ec85815_4058_1_402 P f m)

omit hf hc in
theorem ec85815_4058_1_411 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 51007404630972) ec85815_4058_1_166 (ec85815_4058_1_346 P f m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_4058_1_68 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4058_1_166 ec85815_4058_1_123) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_348 P f m ec85815_4058_1_123 (ec85815_4058_1_68 P) (ec85815_4058_1_321 P f) (ec85815_4058_1_406 P f m)

omit hf hc in
theorem ec85815_4058_1_412 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 51007404630972) ec85815_4058_1_166 (ec85815_4058_1_346 P f m)) (ec85815_4058_1_68 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4058_1_166 ec85815_4058_1_123) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_351 P f m ec85815_4058_1_123 (ec85815_4058_1_68 P) (ec85815_4058_1_321 P f) (ec85815_4058_1_406 P f m)

omit hf hc in
theorem ec85815_4058_1_413 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 51007404630972) ec85815_4058_1_166 (ec85815_4058_1_346 P f m) ec85815_4058_1_123 (ec85815_4058_1_321 P f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_350 P f m ec85815_4058_1_123 (ec85815_4058_1_68 P) (ec85815_4058_1_321 P f) (ec85815_4058_1_406 P f m)

omit hf hc in
theorem ec85815_4058_1_416 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 51007404630972) ec85815_4058_1_166 (ec85815_4058_1_346 P f m) ec85815_4058_1_115 (ec85815_4058_1_317 P f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_350 P f m ec85815_4058_1_115 ec85815_4058_1_131 (ec85815_4058_1_317 P f) (ec85815_4058_1_413 P f m)

omit hf hc in
theorem ec85815_4058_1_417 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 51007404630972) ec85815_4058_1_166 (ec85815_4058_1_346 P f m)) ec85815_4058_1_131 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4058_1_166 ec85815_4058_1_115) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_351 P f m ec85815_4058_1_115 ec85815_4058_1_131 (ec85815_4058_1_317 P f) (ec85815_4058_1_413 P f m)

omit hf hc in
theorem ec85815_4058_1_418 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 51007404630972) ec85815_4058_1_166 (ec85815_4058_1_346 P f m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec85815_4058_1_131) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4058_1_166 ec85815_4058_1_115) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_348 P f m ec85815_4058_1_115 ec85815_4058_1_131 (ec85815_4058_1_317 P f) (ec85815_4058_1_413 P f m)

omit hf hc in
theorem ec85815_4058_1_420 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 51007404630972) ec85815_4058_1_166 (ec85815_4058_1_346 P f m) ec85815_4058_1_106 (ec85815_4058_1_310 P f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_350 P f m ec85815_4058_1_106 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec85815_4058_1_310 P f) (ec85815_4058_1_416 P f m)

omit hf hc in
theorem ec85815_4058_1_421 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 51007404630972) ec85815_4058_1_166 (ec85815_4058_1_346 P f m)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4058_1_166 ec85815_4058_1_106) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_351 P f m ec85815_4058_1_106 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec85815_4058_1_310 P f) (ec85815_4058_1_416 P f m)

omit hf hc in
theorem ec85815_4058_1_422 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 51007404630972) ec85815_4058_1_166 (ec85815_4058_1_346 P f m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4058_1_166 ec85815_4058_1_106) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_348 P f m ec85815_4058_1_106 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec85815_4058_1_310 P f) (ec85815_4058_1_416 P f m)

omit hf hc in
theorem ec85815_4058_1_423 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4058_1_349 P f m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) ec85815_4058_1_201 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec85815_4058_1_349 P f m) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec85815_4058_1_201 (ec85815_4058_1_421 P f m)

omit hf hc in
theorem ec85815_4058_1_425 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 51007404630972) ec85815_4058_1_166 (ec85815_4058_1_346 P f m)) (ec85815_4058_1_112 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4058_1_166 ec85815_4058_1_99) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_351 P f m ec85815_4058_1_99 (ec85815_4058_1_112 P) (ec85815_4058_1_306 P f) (ec85815_4058_1_420 P f m)

omit hf hc in
theorem ec85815_4058_1_426 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 51007404630972) ec85815_4058_1_166 (ec85815_4058_1_346 P f m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_4058_1_112 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4058_1_166 ec85815_4058_1_99) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_348 P f m ec85815_4058_1_99 (ec85815_4058_1_112 P) (ec85815_4058_1_306 P f) (ec85815_4058_1_420 P f m)

omit hf hc in
theorem ec85815_4058_1_427 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 51007404630972) ec85815_4058_1_166 (ec85815_4058_1_346 P f m) ec85815_4058_1_99 (ec85815_4058_1_306 P f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_350 P f m ec85815_4058_1_99 (ec85815_4058_1_112 P) (ec85815_4058_1_306 P f) (ec85815_4058_1_420 P f m)

omit hf hc in
theorem ec85815_4058_1_430 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4058_1_349 P f m) (ec85815_4058_1_40 P) ec85815_4058_1_186 → @Eq.{1} Real (ec85815_4058_1_40 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4058_1_349 P f m) (Nat.add ec85815_4058_1_201 ec85815_4058_1_186) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_354 P f m (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (ec85815_4058_1_40 P) ec85815_4058_1_201 ec85815_4058_1_186 (ec85815_4058_1_423 P f m)

omit hf hc in
theorem ec85815_4058_1_432 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4058_1_349 P f m) ec85815_4058_1_71 ec85815_4058_1_179 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4058_1_349 P f m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_4058_1_112 P) ec85815_4058_1_71) (Nat.add ec85815_4058_1_199 ec85815_4058_1_179) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_353 P f m (ec85815_4058_1_112 P) ec85815_4058_1_71 ec85815_4058_1_199 ec85815_4058_1_179 (ec85815_4058_1_425 P f m)

omit hf hc in
theorem ec85815_4058_1_434 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 51007404630972) ec85815_4058_1_166 (ec85815_4058_1_346 P f m)) (ec85815_4058_1_14 f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4058_1_166 ec85815_4058_1_98) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_351 P f m ec85815_4058_1_98 (ec85815_4058_1_14 f) (ec85815_4058_1_302 P f) (ec85815_4058_1_427 P f m)

omit hf hc in
theorem ec85815_4058_1_435 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 51007404630972) ec85815_4058_1_166 (ec85815_4058_1_346 P f m) ec85815_4058_1_98 (ec85815_4058_1_302 P f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_350 P f m ec85815_4058_1_98 (ec85815_4058_1_14 f) (ec85815_4058_1_302 P f) (ec85815_4058_1_427 P f m)

omit hf hc in
theorem ec85815_4058_1_436 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 51007404630972) ec85815_4058_1_166 (ec85815_4058_1_346 P f m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_4058_1_14 f)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4058_1_166 ec85815_4058_1_98) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_348 P f m ec85815_4058_1_98 (ec85815_4058_1_14 f) (ec85815_4058_1_302 P f) (ec85815_4058_1_427 P f m)

omit hf hc in
theorem ec85815_4058_1_439 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 51007404630972) ec85815_4058_1_166 (ec85815_4058_1_346 P f m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_4058_1_113 f)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4058_1_166 ec85815_4058_1_94) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_348 P f m ec85815_4058_1_94 (ec85815_4058_1_113 f) (ec85815_4058_1_293 P f) (ec85815_4058_1_435 P f m)

omit hf hc in
theorem ec85815_4058_1_440 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 51007404630972) ec85815_4058_1_166 (ec85815_4058_1_346 P f m)) (ec85815_4058_1_113 f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4058_1_166 ec85815_4058_1_94) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_351 P f m ec85815_4058_1_94 (ec85815_4058_1_113 f) (ec85815_4058_1_293 P f) (ec85815_4058_1_435 P f m)

omit hf hc in
theorem ec85815_4058_1_441 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 51007404630972) ec85815_4058_1_166 (ec85815_4058_1_346 P f m) ec85815_4058_1_94 (ec85815_4058_1_293 P f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_350 P f m ec85815_4058_1_94 (ec85815_4058_1_113 f) (ec85815_4058_1_293 P f) (ec85815_4058_1_435 P f m)

omit hf hc in
theorem ec85815_4058_1_443 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 51007404630972) ec85815_4058_1_166 (ec85815_4058_1_346 P f m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_4058_1_124 f)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4058_1_166 ec85815_4058_1_88) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_348 P f m ec85815_4058_1_88 (ec85815_4058_1_124 f) (ec85815_4058_1_269 P) (ec85815_4058_1_441 P f m)

omit hf hc in
theorem ec85815_4058_1_444 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 51007404630972) ec85815_4058_1_166 (ec85815_4058_1_346 P f m) ec85815_4058_1_88 (ec85815_4058_1_269 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_350 P f m ec85815_4058_1_88 (ec85815_4058_1_124 f) (ec85815_4058_1_269 P) (ec85815_4058_1_441 P f m)

omit hf hc in
theorem ec85815_4058_1_445 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 51007404630972) ec85815_4058_1_166 (ec85815_4058_1_346 P f m)) (ec85815_4058_1_124 f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4058_1_166 ec85815_4058_1_88) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_351 P f m ec85815_4058_1_88 (ec85815_4058_1_124 f) (ec85815_4058_1_269 P) (ec85815_4058_1_441 P f m)

omit hf hc in
theorem ec85815_4058_1_446 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 51007404630972) ec85815_4058_1_166 (ec85815_4058_1_346 P f m)) (ec85815_4058_1_40 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4058_1_166 ec85815_4058_1_82) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_351 P f m ec85815_4058_1_82 (ec85815_4058_1_40 P) (ec85815_4058_1_258 P) (ec85815_4058_1_444 P f m)

omit hf hc in
theorem ec85815_4058_1_447 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 51007404630972) ec85815_4058_1_166 (ec85815_4058_1_346 P f m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_4058_1_40 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4058_1_166 ec85815_4058_1_82) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_348 P f m ec85815_4058_1_82 (ec85815_4058_1_40 P) (ec85815_4058_1_258 P) (ec85815_4058_1_444 P f m)

omit hf hc in
theorem ec85815_4058_1_448 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 51007404630972) ec85815_4058_1_166 (ec85815_4058_1_346 P f m) ec85815_4058_1_82 (ec85815_4058_1_258 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_350 P f m ec85815_4058_1_82 (ec85815_4058_1_40 P) (ec85815_4058_1_258 P) (ec85815_4058_1_444 P f m)

omit hf hc in
theorem ec85815_4058_1_450 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4058_1_349 P f m) ec85815_4058_1_20 ec85815_4058_1_224 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4058_1_349 P f m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_4058_1_124 f) ec85815_4058_1_20) (Nat.add ec85815_4058_1_191 ec85815_4058_1_224) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_353 P f m (ec85815_4058_1_124 f) ec85815_4058_1_20 ec85815_4058_1_191 ec85815_4058_1_224 (ec85815_4058_1_445 P f m)

omit hf hc in
theorem ec85815_4058_1_451 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 51007404630972) ec85815_4058_1_166 (ec85815_4058_1_346 P f m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec85815_4058_1_116) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4058_1_166 ec85815_4058_1_59) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_348 P f m ec85815_4058_1_59 ec85815_4058_1_116 (ec85815_4058_1_222 P) (ec85815_4058_1_448 P f m)

omit hf hc in
theorem ec85815_4058_1_452 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 51007404630972) ec85815_4058_1_166 (ec85815_4058_1_346 P f m)) ec85815_4058_1_116 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4058_1_166 ec85815_4058_1_59) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_351 P f m ec85815_4058_1_59 ec85815_4058_1_116 (ec85815_4058_1_222 P) (ec85815_4058_1_448 P f m)

omit hf hc in
theorem ec85815_4058_1_453 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 51007404630972) ec85815_4058_1_166 (ec85815_4058_1_346 P f m) ec85815_4058_1_59 (ec85815_4058_1_222 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_350 P f m ec85815_4058_1_59 ec85815_4058_1_116 (ec85815_4058_1_222 P) (ec85815_4058_1_448 P f m)

omit hf hc in
theorem ec85815_4058_1_458 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4058_1_349 P f m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec85815_4058_1_116) (Nat.mul (nat_lit 100) ec85815_4058_1_185) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_352 P f m ec85815_4058_1_116 ec85815_4058_1_185 (nat_lit 100) (ec85815_4058_1_452 P f m)

omit hf hc in
theorem ec85815_4058_1_459 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 51007404630972) ec85815_4058_1_166 (ec85815_4058_1_346 P f m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_4058_1_134 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4058_1_166 ec85815_4058_1_39) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_348 P f m ec85815_4058_1_39 (ec85815_4058_1_134 P) (ec85815_4058_1_164 P) (ec85815_4058_1_453 P f m)

omit hf hc in
theorem ec85815_4058_1_460 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 51007404630972) ec85815_4058_1_166 (ec85815_4058_1_346 P f m)) (ec85815_4058_1_134 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4058_1_166 ec85815_4058_1_39) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_351 P f m ec85815_4058_1_39 (ec85815_4058_1_134 P) (ec85815_4058_1_164 P) (ec85815_4058_1_453 P f m)

omit hf hc in
theorem ec85815_4058_1_461 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 51007404630972) ec85815_4058_1_166 (ec85815_4058_1_346 P f m) ec85815_4058_1_39 (ec85815_4058_1_164 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_350 P f m ec85815_4058_1_39 (ec85815_4058_1_134 P) (ec85815_4058_1_164 P) (ec85815_4058_1_453 P f m)

omit hf hc in
theorem ec85815_4058_1_466 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 51007404630972) ec85815_4058_1_166 (ec85815_4058_1_346 P f m) ec85815_4058_1_7 ec85815_4058_1_89 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_350 P f m ec85815_4058_1_7 (ec85815_4058_1_141 P) ec85815_4058_1_89 (ec85815_4058_1_461 P f m)

omit hf hc in
theorem ec85815_4058_1_467 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 51007404630972) ec85815_4058_1_166 (ec85815_4058_1_346 P f m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_4058_1_141 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4058_1_166 ec85815_4058_1_7) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_348 P f m ec85815_4058_1_7 (ec85815_4058_1_141 P) ec85815_4058_1_89 (ec85815_4058_1_461 P f m)

omit hf hc in
theorem ec85815_4058_1_468 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 51007404630972) ec85815_4058_1_166 (ec85815_4058_1_346 P f m)) (ec85815_4058_1_141 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4058_1_166 ec85815_4058_1_7) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_351 P f m ec85815_4058_1_7 (ec85815_4058_1_141 P) ec85815_4058_1_89 (ec85815_4058_1_461 P f m)

omit hf hc in
theorem ec85815_4058_1_473 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 51007404630972) ec85815_4058_1_166 (ec85815_4058_1_346 P f m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec85815_4058_1_57) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4058_1_166 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_348 P f m (nat_lit 1) ec85815_4058_1_57 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 51007404630972)) (ec85815_4058_1_466 P f m)

omit hf hc in
theorem ec85815_4058_1_474 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 51007404630972) ec85815_4058_1_166 (ec85815_4058_1_346 P f m)) ec85815_4058_1_57 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4058_1_166 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_351 P f m (nat_lit 1) ec85815_4058_1_57 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 51007404630972)) (ec85815_4058_1_466 P f m)

omit hf hc in
theorem ec85815_4058_1_478 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4058_1_349 P f m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec85815_4058_1_57) (Nat.mul (nat_lit 1048576) ec85815_4058_1_174) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_352 P f m ec85815_4058_1_57 ec85815_4058_1_174 (nat_lit 1048576) (ec85815_4058_1_474 P f m)

omit hf hc in
theorem ec85815_4058_1_480 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec85815_4058_1_57 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4058_1_349 P f m) (Nat.add (nat_lit 0) ec85815_4058_1_174) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_355 P f m OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec85815_4058_1_57 (nat_lit 0) ec85815_4058_1_174 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec85815_4058_1_349 P f m)) (ec85815_4058_1_474 P f m)

omit hf hc in
theorem ec85815_4058_1_481 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4058_1_349 P f m) (Nat.add (nat_lit 0) ec85815_4058_1_174) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_480 P f m OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

omit hf hc in
theorem ec85815_4058_1_483 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4058_1_349 P f m) (Nat.mul (Nat.succ (nat_lit 3445895949042)) ec85815_4058_1_176) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_356 P f m ec85815_4058_1_176 Bool.true (nat_lit 3445895949042) (ec85815_4058_1_481 P f m)

omit hf hc in
theorem ec85815_4058_1_505 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4058_1_349 P f m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_4058_1_124 f) ec85815_4058_1_20) (Nat.add ec85815_4058_1_191 ec85815_4058_1_224) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_450 P f m (ec85815_4058_1_379 P f m)

omit hf hc in
theorem ec85815_4058_1_520 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), @Eq.{1} Real (ec85815_4058_1_40 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4058_1_349 P f m) (Nat.add ec85815_4058_1_201 ec85815_4058_1_186) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_430 P f m (ec85815_4058_1_446 P f m)

omit hf hc in
theorem ec85815_4058_1_521 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4058_1_349 P f m) (Nat.add ec85815_4058_1_201 ec85815_4058_1_186) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_520 P f m (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.neg_rule (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))

omit hf hc in
theorem ec85815_4058_1_524 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4058_1_349 P f m) (Nat.mul (Nat.succ (nat_lit 25599)) ec85815_4058_1_264) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_356 P f m ec85815_4058_1_264 Bool.false (nat_lit 25599) (ec85815_4058_1_521 P f m)

omit hf hc in
theorem ec85815_4058_1_534 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4058_1_349 P f m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_4058_1_112 P) ec85815_4058_1_71) (Nat.add ec85815_4058_1_199 ec85815_4058_1_179) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_432 P f m (ec85815_4058_1_478 P f m)

omit hf hc in
theorem ec85815_4058_1_566 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4058_1_349 P f m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4058_1_349 P f m) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_356 P f m

omit hf hc in
theorem ec85815_4058_1_567 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4058_1_349 P f m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4058_1_349 P f m) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4058_1_349 P f m) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_359 P f m

omit hf hc in
theorem ec85815_4058_1_568 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat), Not (@LE.le.{0} Real Real.instLE (ec85815_4058_1_24 m) (ec85815_4058_1_135 P)) → @LT.lt.{0} Real Real.instLT (ec85815_4058_1_135 P) (ec85815_4058_1_24 m) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (h : Not (@LE.le.{0} Real Real.instLE (ec85815_4058_1_24 m) (ec85815_4058_1_135 P))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec85815_4058_1_24 m) (ec85815_4058_1_135 P) h

omit hf hc in
theorem ec85815_4058_1_569 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat), Not (@LE.le.{0} Real Real.instLE (ec85815_4058_1_24 m) (ec85815_4058_1_135 P)) → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec85815_4058_1_24 m) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (h : Not (@LE.le.{0} Real Real.instLE (ec85815_4058_1_24 m) (ec85815_4058_1_135 P))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec85815_4058_1_135 P) (ec85815_4058_1_24 m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec85815_4058_1_135 P) (ec85815_4058_1_138 P)) (ec85815_4058_1_568 P m h)

omit hf hc in
theorem ec85815_4058_1_573 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec85815_4058_1_35 (ec85815_4058_1_249 P C f) ec85815_4058_1_11 (ec85815_4058_1_197 P C f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4058_1_318 P C f

omit hf hc in
theorem ec85815_4058_1_574 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4) ec85815_4058_1_13 (ec85815_4058_1_152 P C f) ec85815_4058_1_13 (ec85815_4058_1_152 P C f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4058_1_159 P C f

omit hf hc in
theorem ec85815_4058_1_576 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec85815_4058_1_35 (ec85815_4058_1_249 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec85815_4058_1_35 (ec85815_4058_1_249 P C f)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4058_1_35 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4058_1_252 P C f

omit hf hc in
theorem ec85815_4058_1_578 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec85815_4058_1_35 (ec85815_4058_1_249 P C f) ec85815_4058_1_35 (ec85815_4058_1_249 P C f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4058_1_255 P C f

omit hf hc in
theorem ec85815_4058_1_580 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec85815_4058_1_35 (ec85815_4058_1_249 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec85815_4058_1_35 (ec85815_4058_1_249 P C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4058_1_35 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4058_1_254 P C f

omit hf hc in
theorem ec85815_4185_1_4 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LE.le.{0} Real Real.instLE (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)) (@OfNat.ofNat.{0} Nat (nat_lit 300) (instOfNatNat (nat_lit 300)))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@LE.le.{0} Real Real.instLE (Real.exp (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@OfNat.ofNat.{0} Real (nat_lit 10000) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9999) (instOfNatNat (nat_lit 9999))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 9998) (instOfNatNat (nat_lit 9998))))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.scale_bounds P).2.2

omit hf hc in
theorem ec85815_4185_1_79 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_4185_1_37 P C) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec85815_4185_1_37 P C) ec85815_4185_1_30)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec85815_4185_1_37 P C) ec85815_4185_1_30)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec85815_4185_1_30 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_4185_1_37 P C)))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_4185_1_37 P C) → @LE.le.{0} Real Real.instLE (ec85815_4185_1_37 P C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec85815_4185_1_37 P C) ec85815_4185_1_30) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec85815_4185_1_37 P C) ec85815_4185_1_30 (@Eq.refl.{1} Bool Bool.true)).2

omit hf hc in
theorem ec85815_4185_1_123 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec85815_4185_1_120 P))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec85815_4185_1_120 P))) (ec85815_4185_1_120 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec85815_4185_1_120 P)

omit hf hc in
theorem ec85815_4185_1_402 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4185_1_397 P C f m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4185_1_397 P C f m ν) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec85815_4185_1_397 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_751 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), Not (@LE.le.{0} Nat instLENat (ec85815_4185_1_58 m ν) (ec85815_4185_1_93 P C)) → @LT.lt.{0} Real Real.instLT (@Nat.cast.{0} Real Real.instNatCast (ec85815_4185_1_743 P C)) (@Nat.cast.{0} Real Real.instNatCast (ec85815_4185_1_58 m ν)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) (h : Not (@LE.le.{0} Nat instLENat (ec85815_4185_1_58 m ν) (ec85815_4185_1_93 P C))) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natNLe (ec85815_4185_1_58 m ν) (ec85815_4185_1_743 P C) h).1

omit hf hc in
theorem ec85815_4185_1_752 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), Not (@LE.le.{0} Nat instLENat (ec85815_4185_1_58 m ν) (ec85815_4185_1_93 P C)) → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec85815_4185_1_744 m ν) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) (h : Not (@LE.le.{0} Nat instLENat (ec85815_4185_1_58 m ν) (ec85815_4185_1_93 P C))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec85815_4185_1_745 m ν) (ec85815_4185_1_744 m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec85815_4185_1_747 P C) (ec85815_4185_1_745 m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec85815_4185_1_743 P C)).1 (ec85815_4185_1_751 P C m ν h)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe (ec85815_4185_1_745 m ν) (ec85815_4185_1_744 m ν) (ec85815_4185_1_1 m ν))

omit hf hc in
theorem ec85815_4452_1_34 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.scale_bounds P).2.1

omit hf hc in
theorem ec85815_4452_1_48 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)) (@OfNat.ofNat.{0} Nat (nat_lit 300) (instOfNatNat (nat_lit 300)))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.scale_bounds P).2.2.1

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
@[reducible] noncomputable def ec27420_2864_1_814 :
    Nat :=
  Nat.add ec27420_2864_1_739 ec27420_2864_1_793

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end


