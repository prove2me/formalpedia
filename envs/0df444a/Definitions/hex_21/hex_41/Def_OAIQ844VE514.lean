-- Prove2me | Definitions.hex_21.hex_41.Def_OAIQ844VE514
-- name    : OAIQ844VE514
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-17T04:12:11.216171+00:00
-- url     : https://prove2.me/theorems/2141aa76-8fae-5895-87d2-59ace7ea8ca7
-- title:
--   Definitions bundle OAIQ844VE514 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 113 declarations of OpenAI's Lean: 10 definitions and 103 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_3653_1_183`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_3653_1_210`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_3653_1_218`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_3653_1_226`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_3653_1_245`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4825_1_505`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4825_1_511`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5235_1_31`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5235_1_39`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5235_1_50`.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Obstruction_HermiteCost`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/HermiteCost.lean), [`EffectiveVojta_Obstruction_PaddedPath`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/PaddedPath.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE502`, `OAIQ844VE503`, `OAIQ844VE504`, `OAIQ844VE505` and `OAIQ844VE506` of this split.
--
--   **Imported by** (directly, in this split): the bundle `OAIQ844VE519`.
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
import Definitions.hex_f8.hex_43.Def_OAIQ844VE505
import Definitions.hex_a0.hex_09.Def_OAIQ844VE506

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
@[reducible] noncomputable def ec85815_4825_1_505 :
    Nat :=
  Nat.add ec85815_4825_1_451 ec85815_4825_1_265

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_511 :
    Nat :=
  ec85815_4825_1_7 ec85815_4825_1_505

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_31 :
    Nat :=
  ec85815_5235_1_27 (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_39 :
    Nat :=
  Nat.mul (nat_lit 1000000) ec85815_5235_1_31

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_50 :
    Nat :=
  Nat.add ec85815_5235_1_39 ec85815_5235_1_42

omit hf hc in
theorem ec85815_5235_1_181 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec85815_5235_1_18 ec85815_5235_1_89 ec85815_5235_1_3 ec85815_5235_1_43 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4000004) ec85815_5235_1_18 ec85815_5235_1_89 ec85815_5235_1_3 ec85815_5235_1_64 ec85815_5235_1_43 ec85815_5235_1_95

omit hf hc in
theorem ec85815_5235_1_264 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5235_1_252 P m i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec85815_5235_1_120 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5235_1_252 P m i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (Nat.mul n ec85815_5235_1_120) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_256 P m i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec85815_5235_1_120

omit hf hc in
theorem ec85815_5235_1_265 :
    @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec85815_5235_1_64 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4000004) ec85815_5235_1_18 ec85815_5235_1_89 (Nat.add ec85815_5235_1_46 ec85815_5235_1_50) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec85815_5235_1_64 (nat_lit 0) (ec85815_5235_1_27 ec85815_5235_1_3) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec85815_5235_1_99) (ec85815_5235_1_100 ec85815_5235_1_3 ec85815_5235_1_64 ec85815_5235_1_43 ec85815_5235_1_95) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec85815_5235_1_99 ec85815_5235_1_46 ec85815_5235_1_50 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec85815_5235_1_99 ec85815_5235_1_41 Bool.true (nat_lit 999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec85815_5235_1_99 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec85815_5235_1_30 (nat_lit 0) ec85815_5235_1_35 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec85815_5235_1_99) (ec85815_5235_1_96 (nat_lit 1) ec85815_5235_1_30 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec85815_5235_1_181) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec85815_5235_1_99 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) ec85815_5235_1_30) ec85815_5235_1_64 ec85815_5235_1_39 ec85815_5235_1_42 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec85815_5235_1_99 ec85815_5235_1_30 ec85815_5235_1_31 (nat_lit 1000000) (ec85815_5235_1_100 (nat_lit 1) ec85815_5235_1_30 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec85815_5235_1_181)) (ec85815_5235_1_96 ec85815_5235_1_3 ec85815_5235_1_64 ec85815_5235_1_43 ec85815_5235_1_95) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec85815_5235_1_64 ec85815_5235_1_30 Bool.false (nat_lit 1000000) (nat_lit 0) ec85815_5235_1_62)))

omit hf hc in
theorem ec85815_5235_1_273 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2507115855767621640) ec85815_5235_1_94 (ec85815_5235_1_246 P m i)) (ec85815_5235_1_82 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5235_1_94 ec85815_5235_1_85) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_251 P m i ec85815_5235_1_85 (ec85815_5235_1_82 P) (ec85815_5235_1_239 P m i) (ec85815_5235_1_271 P m i)

omit hf hc in
theorem ec85815_5235_1_279 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @Eq.{1} Real (ec85815_5235_1_76 P) (ec85815_5235_1_68 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5235_1_252 P m i) (Nat.add ec85815_5235_1_159 ec85815_5235_1_161) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_255 P m i (ec85815_5235_1_76 P) (ec85815_5235_1_68 P) ec85815_5235_1_159 ec85815_5235_1_161 (ec85815_5235_1_250 P m i ec85815_5235_1_87 (ec85815_5235_1_76 P) (ec85815_5235_1_242 P m i) (ec85815_5235_1_269 P m i)) (ec85815_5235_1_251 P m i ec85815_5235_1_91 (ec85815_5235_1_68 P) (ec85815_5235_1_243 P m i) (ec85815_5235_1_268 P m i))

omit hf hc in
theorem ec85815_5235_1_280 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5235_1_252 P m i) (Nat.add ec85815_5235_1_159 ec85815_5235_1_161) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_279 P m i (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec85815_5235_1_68 P)).2

omit hf hc in
theorem ec85815_5235_1_282 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2507115855767621640) ec85815_5235_1_94 (ec85815_5235_1_246 P m i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_5235_1_69 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5235_1_94 ec85815_5235_1_81) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_250 P m i ec85815_5235_1_81 (ec85815_5235_1_69 P) (ec85815_5235_1_236 P m i) (ec85815_5235_1_277 P m i)

omit hf hc in
theorem ec85815_5235_1_284 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2507115855767621640) ec85815_5235_1_94 (ec85815_5235_1_246 P m i)) (ec85815_5235_1_69 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5235_1_94 ec85815_5235_1_81) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_251 P m i ec85815_5235_1_81 (ec85815_5235_1_69 P) (ec85815_5235_1_236 P m i) (ec85815_5235_1_277 P m i)

omit hf hc in
theorem ec85815_5235_1_285 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5235_1_252 P m i) ec85815_5235_1_189 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5235_1_252 P m i) (Nat.add ec85815_5235_1_206 ec85815_5235_1_189) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_257 P m i ec85815_5235_1_206 ec85815_5235_1_189 Bool.false Bool.false (ec85815_5235_1_280 P m i)

omit hf hc in
theorem ec85815_5235_1_287 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @Eq.{1} Real (ec85815_5235_1_82 P) (ec85815_5235_1_78 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5235_1_252 P m i) (Nat.add ec85815_5235_1_162 ec85815_5235_1_153) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_262 P m i (ec85815_5235_1_78 P) (ec85815_5235_1_82 P) ec85815_5235_1_162 ec85815_5235_1_153 (ec85815_5235_1_250 P m i ec85815_5235_1_93 (ec85815_5235_1_78 P) (ec85815_5235_1_245 P m i) (ec85815_5235_1_248 P m i)) (ec85815_5235_1_273 P m i)

omit hf hc in
theorem ec85815_5235_1_288 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5235_1_252 P m i) (Nat.add ec85815_5235_1_162 ec85815_5235_1_153) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_287 P m i (ec85815_5235_1_79 P).2

omit hf hc in
theorem ec85815_5235_1_289 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5235_1_252 P m i) (ec85815_5235_1_77 P) ec85815_5235_1_142 → @Eq.{1} Real (ec85815_5235_1_77 P) (ec85815_5235_1_69 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5235_1_252 P m i) (Nat.add ec85815_5235_1_147 ec85815_5235_1_142) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_262 P m i (ec85815_5235_1_69 P) (ec85815_5235_1_77 P) ec85815_5235_1_147 ec85815_5235_1_142 (ec85815_5235_1_282 P m i)

omit hf hc in
theorem ec85815_5235_1_290 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2507115855767621640) ec85815_5235_1_94 (ec85815_5235_1_246 P m i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec85815_5235_1_11) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5235_1_94 ec85815_5235_1_75) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_250 P m i ec85815_5235_1_75 ec85815_5235_1_11 (ec85815_5235_1_232 P m i) (ec85815_5235_1_283 P m i)

omit hf hc in
theorem ec85815_5235_1_293 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5235_1_252 P m i) (Nat.mul (Nat.succ (nat_lit 65535)) ec85815_5235_1_205) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_253 P m i ec85815_5235_1_205 Bool.false (nat_lit 65535) (ec85815_5235_1_288 P m i)

omit hf hc in
theorem ec85815_5235_1_295 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5235_1_252 P m i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec85815_5235_1_11)) (Nat.mul (nat_lit 6) ec85815_5235_1_145) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_259 P m i ec85815_5235_1_11 ec85815_5235_1_145 (nat_lit 6) (ec85815_5235_1_290 P m i)

omit hf hc in
theorem ec85815_5235_1_296 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2507115855767621640) ec85815_5235_1_94 (ec85815_5235_1_246 P m i)) (ec85815_5235_1_77 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5235_1_94 ec85815_5235_1_70) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_251 P m i ec85815_5235_1_70 (ec85815_5235_1_77 P) (ec85815_5235_1_227 P m i) (ec85815_5235_1_291 P m i)

omit hf hc in
theorem ec85815_5235_1_298 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2507115855767621640) ec85815_5235_1_94 (ec85815_5235_1_246 P m i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_5235_1_77 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5235_1_94 ec85815_5235_1_70) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_250 P m i ec85815_5235_1_70 (ec85815_5235_1_77 P) (ec85815_5235_1_227 P m i) (ec85815_5235_1_291 P m i)

omit hf hc in
theorem ec85815_5235_1_299 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5235_1_252 P m i) ec85815_5235_1_221 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5235_1_252 P m i) (Nat.add ec85815_5235_1_207 ec85815_5235_1_221) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_257 P m i ec85815_5235_1_207 ec85815_5235_1_221 Bool.false Bool.false (ec85815_5235_1_293 P m i)

omit hf hc in
theorem ec85815_5235_1_300 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5235_1_252 P m i) ec85815_5235_1_15 ec85815_5235_1_135 → @Eq.{1} Real ec85815_5235_1_15 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec85815_5235_1_11) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5235_1_252 P m i) (Nat.add ec85815_5235_1_149 ec85815_5235_1_135) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_262 P m i (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec85815_5235_1_11) ec85815_5235_1_15 ec85815_5235_1_149 ec85815_5235_1_135 (ec85815_5235_1_295 P m i)

omit hf hc in
theorem ec85815_5235_1_301 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5235_1_252 P m i) (ec85815_5235_1_10 P) ec85815_5235_1_156 → @LE.le.{0} Real Real.instLE (ec85815_5235_1_77 P) (ec85815_5235_1_10 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5235_1_252 P m i) (Nat.add ec85815_5235_1_143 ec85815_5235_1_156) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_260 P m i (ec85815_5235_1_77 P) (ec85815_5235_1_10 P) ec85815_5235_1_143 ec85815_5235_1_156 (ec85815_5235_1_298 P m i)

omit hf hc in
theorem ec85815_5235_1_302 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2507115855767621640) ec85815_5235_1_94 (ec85815_5235_1_246 P m i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_5235_1_24 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5235_1_94 ec85815_5235_1_66) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_250 P m i ec85815_5235_1_66 (ec85815_5235_1_24 P) (ec85815_5235_1_226 P m i) (ec85815_5235_1_297 P m i)

omit hf hc in
theorem ec85815_5235_1_303 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2507115855767621640) ec85815_5235_1_94 (ec85815_5235_1_246 P m i)) (ec85815_5235_1_24 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5235_1_94 ec85815_5235_1_66) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_251 P m i ec85815_5235_1_66 (ec85815_5235_1_24 P) (ec85815_5235_1_226 P m i) (ec85815_5235_1_297 P m i)

omit hf hc in
theorem ec85815_5235_1_305 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5235_1_252 P m i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec85815_5235_1_24 P))) (Nat.mul (nat_lit 300) ec85815_5235_1_139) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_259 P m i (ec85815_5235_1_24 P) ec85815_5235_1_139 (nat_lit 300) (ec85815_5235_1_302 P m i)

omit hf hc in
theorem ec85815_5235_1_307 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2507115855767621640) ec85815_5235_1_94 (ec85815_5235_1_246 P m i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_5235_1_59 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5235_1_94 ec85815_5235_1_63) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_250 P m i ec85815_5235_1_63 (ec85815_5235_1_59 P) (ec85815_5235_1_222 P m i) (ec85815_5235_1_304 P m i)

omit hf hc in
theorem ec85815_5235_1_308 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2507115855767621640) ec85815_5235_1_94 (ec85815_5235_1_246 P m i)) (ec85815_5235_1_59 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5235_1_94 ec85815_5235_1_63) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_251 P m i ec85815_5235_1_63 (ec85815_5235_1_59 P) (ec85815_5235_1_222 P m i) (ec85815_5235_1_304 P m i)

omit hf hc in
theorem ec85815_5235_1_310 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5235_1_252 P m i) (ec85815_5235_1_59 P) ec85815_5235_1_136 → @Eq.{1} Real (ec85815_5235_1_59 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec85815_5235_1_24 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5235_1_252 P m i) (Nat.add ec85815_5235_1_141 ec85815_5235_1_136) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_262 P m i (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec85815_5235_1_24 P)) (ec85815_5235_1_59 P) ec85815_5235_1_141 ec85815_5235_1_136 (ec85815_5235_1_305 P m i)

omit hf hc in
theorem ec85815_5235_1_311 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5235_1_252 P m i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec85815_5235_1_59 P))) (Nat.mul (nat_lit 65536) ec85815_5235_1_137) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_259 P m i (ec85815_5235_1_59 P) ec85815_5235_1_137 (nat_lit 65536) (ec85815_5235_1_307 P m i)

omit hf hc in
theorem ec85815_5235_1_314 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2507115855767621640) ec85815_5235_1_94 (ec85815_5235_1_246 P m i)) ec85815_5235_1_15 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5235_1_94 ec85815_5235_1_61) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_251 P m i ec85815_5235_1_61 ec85815_5235_1_15 (ec85815_5235_1_219 P m i) (ec85815_5235_1_306 P m i)

omit hf hc in
theorem ec85815_5235_1_316 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5235_1_252 P m i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_5235_1_55 P) ec85815_5235_1_37) ec85815_5235_1_168 → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec85815_5235_1_59 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_5235_1_55 P) ec85815_5235_1_37) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5235_1_252 P m i) (Nat.add ec85815_5235_1_138 ec85815_5235_1_168) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_261 P m i (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec85815_5235_1_59 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_5235_1_55 P) ec85815_5235_1_37) ec85815_5235_1_138 ec85815_5235_1_168 (ec85815_5235_1_311 P m i)

omit hf hc in
theorem ec85815_5235_1_321 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2507115855767621640) ec85815_5235_1_94 (ec85815_5235_1_246 P m i)) (ec85815_5235_1_38 P i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5235_1_94 ec85815_5235_1_54) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_251 P m i ec85815_5235_1_54 (ec85815_5235_1_38 P i) (ec85815_5235_1_213 P m) (ec85815_5235_1_317 P m i)

omit hf hc in
theorem ec85815_5235_1_326 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2507115855767621640) ec85815_5235_1_94 (ec85815_5235_1_246 P m i)) (ec85815_5235_1_88 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5235_1_94 ec85815_5235_1_49) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_251 P m i ec85815_5235_1_49 (ec85815_5235_1_88 P) (ec85815_5235_1_204 P m) (ec85815_5235_1_322 P m i)

omit hf hc in
theorem ec85815_5235_1_328 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2507115855767621640) ec85815_5235_1_94 (ec85815_5235_1_246 P m i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_5235_1_88 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5235_1_94 ec85815_5235_1_49) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_250 P m i ec85815_5235_1_49 (ec85815_5235_1_88 P) (ec85815_5235_1_204 P m) (ec85815_5235_1_322 P m i)

omit hf hc in
theorem ec85815_5235_1_329 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5235_1_252 P m i) ec85815_5235_1_37 ec85815_5235_1_107 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5235_1_252 P m i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_5235_1_88 P) ec85815_5235_1_37) (Nat.add ec85815_5235_1_127 ec85815_5235_1_107) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_258 P m i (ec85815_5235_1_88 P) ec85815_5235_1_37 ec85815_5235_1_127 ec85815_5235_1_107 (ec85815_5235_1_326 P m i)

omit hf hc in
theorem ec85815_5235_1_333 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5235_1_252 P m i) (ec85815_5235_1_38 P i) ec85815_5235_1_129 → @LE.le.{0} Real Real.instLE (ec85815_5235_1_88 P) (ec85815_5235_1_38 P i) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5235_1_252 P m i) (Nat.add ec85815_5235_1_128 ec85815_5235_1_129) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_260 P m i (ec85815_5235_1_88 P) (ec85815_5235_1_38 P i) ec85815_5235_1_128 ec85815_5235_1_129 (ec85815_5235_1_328 P m i)

omit hf hc in
theorem ec85815_5235_1_334 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @LE.le.{0} Real Real.instLE (ec85815_5235_1_77 P) (ec85815_5235_1_10 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5235_1_252 P m i) (Nat.add ec85815_5235_1_143 ec85815_5235_1_156) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_301 P m i (ec85815_5235_1_251 P m i ec85815_5235_1_86 (ec85815_5235_1_10 P) (ec85815_5235_1_240 P m i) (ec85815_5235_1_270 P m i))

omit hf hc in
theorem ec85815_5235_1_335 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5235_1_252 P m i) (Nat.add ec85815_5235_1_143 ec85815_5235_1_156) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_334 P m i (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec85815_5235_1_72 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (ec85815_5235_1_9 P) (ec85815_5235_1_74 P))

omit hf hc in
theorem ec85815_5235_1_338 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2507115855767621640) ec85815_5235_1_94 (ec85815_5235_1_246 P m i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5235_1_94 ec85815_5235_1_47) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_251 P m i ec85815_5235_1_47 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec85815_5235_1_183 P m) (ec85815_5235_1_332 P m i)

omit hf hc in
theorem ec85815_5235_1_339 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2507115855767621640) ec85815_5235_1_94 (ec85815_5235_1_246 P m i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5235_1_94 ec85815_5235_1_47) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_250 P m i ec85815_5235_1_47 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec85815_5235_1_183 P m) (ec85815_5235_1_332 P m i)

omit hf hc in
theorem ec85815_5235_1_340 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5235_1_252 P m i) (Nat.mul (Nat.succ (nat_lit 65535)) ec85815_5235_1_200) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_253 P m i ec85815_5235_1_200 Bool.false (nat_lit 65535) (ec85815_5235_1_335 P m i)

omit hf hc in
theorem ec85815_5235_1_341 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5235_1_252 P m i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (Nat.mul (nat_lit 3) ec85815_5235_1_120) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_264 P m i (nat_lit 3) (ec85815_5235_1_338 P m i)

omit hf hc in
theorem ec85815_5235_1_342 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5235_1_252 P m i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 400) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (Nat.mul (nat_lit 400) ec85815_5235_1_120) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_264 P m i (nat_lit 400) (ec85815_5235_1_338 P m i)

omit hf hc in
theorem ec85815_5235_1_343 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5235_1_252 P m i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) (Nat.mul (nat_lit 10000) ec85815_5235_1_121) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_259 P m i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec85815_5235_1_121 (nat_lit 10000) (ec85815_5235_1_339 P m i)

omit hf hc in
theorem ec85815_5235_1_344 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2507115855767621640) ec85815_5235_1_94 (ec85815_5235_1_246 P m i)) (ec85815_5235_1_55 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5235_1_94 ec85815_5235_1_45) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_251 P m i ec85815_5235_1_45 (ec85815_5235_1_55 P) (ec85815_5235_1_164 P m) (ec85815_5235_1_337 P m i)

omit hf hc in
theorem ec85815_5235_1_345 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2507115855767621640) ec85815_5235_1_94 (ec85815_5235_1_246 P m i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_5235_1_55 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5235_1_94 ec85815_5235_1_45) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_250 P m i ec85815_5235_1_45 (ec85815_5235_1_55 P) (ec85815_5235_1_164 P m) (ec85815_5235_1_337 P m i)

omit hf hc in
theorem ec85815_5235_1_347 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5235_1_252 P m i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_5235_1_16 P))) ec85815_5235_1_126 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec85815_5235_1_252 P m i) (ec85815_5235_1_16 P) ec85815_5235_1_126 (ec85815_5235_1_342 P m i)

omit hf hc in
theorem ec85815_5235_1_348 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5235_1_252 P m i) ec85815_5235_1_223 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5235_1_252 P m i) (Nat.add ec85815_5235_1_202 ec85815_5235_1_223) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_257 P m i ec85815_5235_1_202 ec85815_5235_1_223 Bool.false Bool.true (ec85815_5235_1_340 P m i)

omit hf hc in
theorem ec85815_5235_1_352 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5235_1_252 P m i) (ec85815_5235_1_69 P) ec85815_5235_1_148 → @Eq.{1} Real (ec85815_5235_1_69 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5235_1_252 P m i) (Nat.add ec85815_5235_1_125 ec85815_5235_1_148) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_262 P m i (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (ec85815_5235_1_69 P) ec85815_5235_1_125 ec85815_5235_1_148 (ec85815_5235_1_343 P m i)

omit hf hc in
theorem ec85815_5235_1_353 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5235_1_252 P m i) ec85815_5235_1_37 ec85815_5235_1_107 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5235_1_252 P m i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_5235_1_55 P) ec85815_5235_1_37) (Nat.add ec85815_5235_1_119 ec85815_5235_1_107) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_258 P m i (ec85815_5235_1_55 P) ec85815_5235_1_37 ec85815_5235_1_119 ec85815_5235_1_107 (ec85815_5235_1_344 P m i)

omit hf hc in
theorem ec85815_5235_1_354 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5235_1_252 P m i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec85815_5235_1_120 → @LE.le.{0} Real Real.instLE (ec85815_5235_1_55 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5235_1_252 P m i) (Nat.add ec85815_5235_1_118 ec85815_5235_1_120) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_260 P m i (ec85815_5235_1_55 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec85815_5235_1_118 ec85815_5235_1_120 (ec85815_5235_1_345 P m i)

omit hf hc in
theorem ec85815_5235_1_358 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5235_1_252 P m i) (ec85815_5235_1_78 P) ec85815_5235_1_163 → @Eq.{1} Real (ec85815_5235_1_78 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_5235_1_16 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5235_1_252 P m i) (Nat.add ec85815_5235_1_126 ec85815_5235_1_163) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_262 P m i (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_5235_1_16 P)) (ec85815_5235_1_78 P) ec85815_5235_1_126 ec85815_5235_1_163 (ec85815_5235_1_347 P m i)

omit hf hc in
theorem ec85815_5235_1_360 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @Eq.{1} Real (ec85815_5235_1_77 P) (ec85815_5235_1_69 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5235_1_252 P m i) (Nat.add ec85815_5235_1_147 ec85815_5235_1_142) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_289 P m i (ec85815_5235_1_296 P m i)

omit hf hc in
theorem ec85815_5235_1_361 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5235_1_252 P m i) (Nat.add ec85815_5235_1_147 ec85815_5235_1_142) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_360 P m i (ec85815_5235_1_71 P).2

omit hf hc in
theorem ec85815_5235_1_363 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2507115855767621640) ec85815_5235_1_94 (ec85815_5235_1_246 P m i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_5235_1_34 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5235_1_94 ec85815_5235_1_19) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_250 P m i ec85815_5235_1_19 (ec85815_5235_1_34 P) ec85815_5235_1_92 (ec85815_5235_1_357 P m i)

omit hf hc in
theorem ec85815_5235_1_371 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5235_1_252 P m i) (Nat.mul (Nat.succ (nat_lit 65535)) ec85815_5235_1_197) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_253 P m i ec85815_5235_1_197 Bool.false (nat_lit 65535) (ec85815_5235_1_361 P m i)

omit hf hc in
theorem ec85815_5235_1_372 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5235_1_252 P m i) (ec85815_5235_1_24 P) ec85815_5235_1_140 → @LE.le.{0} Real Real.instLE (ec85815_5235_1_34 P) (ec85815_5235_1_24 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5235_1_252 P m i) (Nat.add ec85815_5235_1_109 ec85815_5235_1_140) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_260 P m i (ec85815_5235_1_34 P) (ec85815_5235_1_24 P) ec85815_5235_1_109 ec85815_5235_1_140 (ec85815_5235_1_363 P m i)

omit hf hc in
theorem ec85815_5235_1_374 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @Eq.{1} Real (ec85815_5235_1_78 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_5235_1_16 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5235_1_252 P m i) (Nat.add ec85815_5235_1_126 ec85815_5235_1_163) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_358 P m i (ec85815_5235_1_251 P m i ec85815_5235_1_93 (ec85815_5235_1_78 P) (ec85815_5235_1_245 P m i) (ec85815_5235_1_248 P m i))

omit hf hc in
theorem ec85815_5235_1_375 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5235_1_252 P m i) (Nat.add ec85815_5235_1_126 ec85815_5235_1_163) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_374 P m i (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec85815_5235_1_78 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) Bool.true (nat_lit 400) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec85815_5235_1_60 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) Bool.true (nat_lit 400) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.negate ec85815_5235_1_51 Bool.false (nat_lit 400) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 400)))))

omit hf hc in
theorem ec85815_5235_1_381 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5235_1_252 P m i) ec85815_5235_1_224 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5235_1_252 P m i) (Nat.add ec85815_5235_1_199 ec85815_5235_1_224) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_257 P m i ec85815_5235_1_199 ec85815_5235_1_224 Bool.false Bool.false (ec85815_5235_1_371 P m i)

omit hf hc in
theorem ec85815_5235_1_382 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @Eq.{1} Real (ec85815_5235_1_68 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5235_1_252 P m i) (Nat.add ec85815_5235_1_160 ec85815_5235_1_124) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_255 P m i (ec85815_5235_1_68 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) ec85815_5235_1_160 ec85815_5235_1_124 (ec85815_5235_1_250 P m i ec85815_5235_1_91 (ec85815_5235_1_68 P) (ec85815_5235_1_243 P m i) (ec85815_5235_1_268 P m i)) (ec85815_5235_1_341 P m i)

omit hf hc in
theorem ec85815_5235_1_383 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5235_1_252 P m i) (Nat.add ec85815_5235_1_160 ec85815_5235_1_124) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_382 P m i (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec85815_5235_1_68 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) Bool.false (nat_lit 3) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec85815_5235_1_53 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) Bool.false (nat_lit 3) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 3))))

omit hf hc in
theorem ec85815_5235_1_384 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5235_1_252 P m i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec85815_5235_1_30) (Nat.mul (nat_lit 1048576) ec85815_5235_1_101) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_256 P m i ec85815_5235_1_30 ec85815_5235_1_101 (nat_lit 1048576) (ec85815_5235_1_378 P m i)

omit hf hc in
theorem ec85815_5235_1_386 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5235_1_252 P m i) (Nat.mul (Nat.succ (nat_lit 65535)) ec85815_5235_1_196) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_253 P m i ec85815_5235_1_196 Bool.false (nat_lit 65535) (ec85815_5235_1_375 P m i)

omit hf hc in
theorem ec85815_5235_1_388 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5235_1_252 P m i) ec85815_5235_1_198 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5235_1_252 P m i) (Nat.add ec85815_5235_1_194 ec85815_5235_1_198) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_257 P m i ec85815_5235_1_194 ec85815_5235_1_198 Bool.false Bool.false (ec85815_5235_1_383 P m i)

omit hf hc in
theorem ec85815_5235_1_396 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @Eq.{1} Real ec85815_5235_1_15 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec85815_5235_1_11) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5235_1_252 P m i) (Nat.add ec85815_5235_1_149 ec85815_5235_1_135) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_300 P m i (ec85815_5235_1_314 P m i)

omit hf hc in
theorem ec85815_5235_1_397 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5235_1_252 P m i) (Nat.add ec85815_5235_1_149 ec85815_5235_1_135) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_396 P m i (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.false (nat_lit 15625) (nat_lit 6) (nat_lit 5) (@Eq.refl.{1} Bool Bool.true))

omit hf hc in
theorem ec85815_5235_1_398 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5235_1_252 P m i) (Nat.mul (Nat.succ (nat_lit 12369505753497599)) ec85815_5235_1_191) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_253 P m i ec85815_5235_1_191 Bool.false (nat_lit 12369505753497599) (ec85815_5235_1_397 P m i)

omit hf hc in
theorem ec85815_5235_1_399 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @Eq.{1} Real (ec85815_5235_1_59 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec85815_5235_1_24 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5235_1_252 P m i) (Nat.add ec85815_5235_1_141 ec85815_5235_1_136) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_310 P m i (ec85815_5235_1_308 P m i)

omit hf hc in
theorem ec85815_5235_1_400 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5235_1_252 P m i) (Nat.add ec85815_5235_1_141 ec85815_5235_1_136) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_399 P m i (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec85815_5235_1_0 P) ec85815_5235_1_23 (@Eq.refl.{1} Bool Bool.true)).2.2.1

omit hf hc in
theorem ec85815_5235_1_401 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5235_1_252 P m i) ec85815_5235_1_214 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5235_1_252 P m i) (Nat.add ec85815_5235_1_195 ec85815_5235_1_214) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_257 P m i ec85815_5235_1_195 ec85815_5235_1_214 Bool.false Bool.false (ec85815_5235_1_398 P m i)

omit hf hc in
theorem ec85815_5235_1_402 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5235_1_252 P m i) (Nat.mul (Nat.succ (nat_lit 41231685844991)) ec85815_5235_1_190) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_253 P m i ec85815_5235_1_190 Bool.false (nat_lit 41231685844991) (ec85815_5235_1_400 P m i)

omit hf hc in
theorem ec85815_5235_1_403 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @Eq.{1} Real (ec85815_5235_1_69 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5235_1_252 P m i) (Nat.add ec85815_5235_1_125 ec85815_5235_1_148) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_352 P m i (ec85815_5235_1_284 P m i)

omit hf hc in
theorem ec85815_5235_1_404 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5235_1_252 P m i) (Nat.add ec85815_5235_1_125 ec85815_5235_1_148) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_403 P m i (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec85815_5235_1_69 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) Bool.false (nat_lit 10000) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec85815_5235_1_52 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) Bool.false (nat_lit 10000) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10000))))

omit hf hc in
theorem ec85815_5235_1_405 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5235_1_252 P m i) (Nat.mul (Nat.succ (nat_lit 65535)) ec85815_5235_1_187) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_253 P m i ec85815_5235_1_187 Bool.false (nat_lit 65535) (ec85815_5235_1_404 P m i)

omit hf hc in
theorem ec85815_5235_1_410 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @LE.le.{0} Real Real.instLE (ec85815_5235_1_88 P) (ec85815_5235_1_38 P i) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5235_1_252 P m i) (Nat.add ec85815_5235_1_128 ec85815_5235_1_129) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_333 P m i (ec85815_5235_1_321 P m i)

omit hf hc in
theorem ec85815_5235_1_411 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @Ne.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5235_1_252 P m i) (Nat.add ec85815_5235_1_128 ec85815_5235_1_129) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (hi : @Ne.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P)) ↦ ec85815_5235_1_410 P m i (ec85815_5235_1_13 P i hi).2.1

omit hf hc in
theorem ec85815_5235_1_413 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @Ne.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5235_1_252 P m i) ec85815_5235_1_192 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5235_1_252 P m i) (Nat.add ec85815_5235_1_180 ec85815_5235_1_192) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (hi : @Ne.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P)) ↦ ec85815_5235_1_257 P m i ec85815_5235_1_180 ec85815_5235_1_192 Bool.false Bool.false (ec85815_5235_1_411 P m i hi)

omit hf hc in
theorem ec85815_5235_1_414 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @LE.le.{0} Real Real.instLE (ec85815_5235_1_34 P) (ec85815_5235_1_24 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5235_1_252 P m i) (Nat.add ec85815_5235_1_109 ec85815_5235_1_140) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_372 P m i (ec85815_5235_1_303 P m i)

omit hf hc in
theorem ec85815_5235_1_416 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5235_1_252 P m i) (Nat.add ec85815_5235_1_109 ec85815_5235_1_140) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_414 P m i (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec85815_5235_1_22 P) (ec85815_5235_1_0 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.scale_bounds P).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec85815_5235_1_64 (ec85815_5235_1_22 P) ec85815_5235_1_265 (ec85815_5235_1_67 P)))

omit hf hc in
theorem ec85815_5235_1_417 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5235_1_252 P m i) (Nat.mul (Nat.succ (nat_lit 12369505753497599)) ec85815_5235_1_178) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_253 P m i ec85815_5235_1_178 Bool.false (nat_lit 12369505753497599) (ec85815_5235_1_416 P m i)

omit hf hc in
theorem ec85815_5235_1_422 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @LE.le.{0} Real Real.instLE (ec85815_5235_1_55 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5235_1_252 P m i) (Nat.add ec85815_5235_1_118 ec85815_5235_1_120) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_354 P m i (ec85815_5235_1_338 P m i)

omit hf hc in
theorem ec85815_5235_1_423 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5235_1_252 P m i) (Nat.add ec85815_5235_1_118 ec85815_5235_1_120) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_422 P m i (ec85815_5235_1_8 P).1

omit hf hc in
theorem ec85815_5235_1_424 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5235_1_252 P m i) (Nat.mul (Nat.succ (nat_lit 629145596)) ec85815_5235_1_173) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_253 P m i ec85815_5235_1_173 Bool.false (nat_lit 629145596) (ec85815_5235_1_423 P m i)

omit hf hc in
theorem ec85815_5235_1_425 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5235_1_252 P m i) (Nat.add ec85815_5235_1_206 ec85815_5235_1_189) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_285 P m i (ec85815_5235_1_405 P m i)

omit hf hc in
theorem ec85815_5235_1_426 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5235_1_252 P m i) ec85815_5235_1_218 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5235_1_252 P m i) (Nat.add ec85815_5235_1_174 ec85815_5235_1_218) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_257 P m i ec85815_5235_1_174 ec85815_5235_1_218 Bool.false Bool.false (ec85815_5235_1_424 P m i)

omit hf hc in
theorem ec85815_5235_1_429 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5235_1_252 P m i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_5235_1_88 P) ec85815_5235_1_37) (Nat.add ec85815_5235_1_127 ec85815_5235_1_107) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_329 P m i (ec85815_5235_1_384 P m i)

omit hf hc in
theorem ec85815_5235_1_432 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5235_1_252 P m i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_5235_1_55 P) ec85815_5235_1_37) (Nat.add ec85815_5235_1_119 ec85815_5235_1_107) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_353 P m i (ec85815_5235_1_384 P m i)

omit hf hc in
theorem ec85815_5235_1_439 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5235_1_252 P m i) (Nat.add ec85815_5235_1_194 ec85815_5235_1_198) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_388 P m i (ec85815_5235_1_386 P m i)

omit hf hc in
theorem ec85815_5235_1_446 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec85815_5235_1_59 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_5235_1_55 P) ec85815_5235_1_37) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5235_1_252 P m i) (Nat.add ec85815_5235_1_138 ec85815_5235_1_168) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_316 P m i (ec85815_5235_1_432 P m i)

omit hf hc in
theorem ec85815_5235_1_447 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5235_1_252 P m i) (Nat.add ec85815_5235_1_138 ec85815_5235_1_168) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_446 P m i ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec85815_5235_1_55 P)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules (ec85815_5235_1_0 P) ec85815_5235_1_23 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 150))).1)

omit hf hc in
theorem ec85815_5235_1_448 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5235_1_252 P m i) (Nat.mul (Nat.succ (nat_lit 629145596)) ec85815_5235_1_208) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_253 P m i ec85815_5235_1_208 Bool.true (nat_lit 629145596) (ec85815_5235_1_447 P m i)

omit hf hc in
theorem ec85815_5235_1_449 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5235_1_252 P m i) (Nat.add ec85815_5235_1_207 ec85815_5235_1_221) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_299 P m i (ec85815_5235_1_439 P m i)

omit hf hc in
theorem ec85815_5235_1_450 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5235_1_252 P m i) ec85815_5235_1_179 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5235_1_252 P m i) (Nat.add ec85815_5235_1_209 ec85815_5235_1_179) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_257 P m i ec85815_5235_1_209 ec85815_5235_1_179 Bool.true Bool.false (ec85815_5235_1_448 P m i)

omit hf hc in
theorem ec85815_5235_1_451 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @Ne.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5235_1_252 P m i) (Nat.add ec85815_5235_1_180 ec85815_5235_1_192) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (hi : @Ne.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P)) ↦ ec85815_5235_1_413 P m i hi (ec85815_5235_1_402 P m i)

omit hf hc in
theorem ec85815_5235_1_452 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5235_1_252 P m i) (Nat.add ec85815_5235_1_199 ec85815_5235_1_224) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_381 P m i (ec85815_5235_1_425 P m i)

omit hf hc in
theorem ec85815_5235_1_453 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5235_1_252 P m i) ec85815_5235_1_235 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5235_1_252 P m i) (Nat.add ec85815_5235_1_234 ec85815_5235_1_235) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_257 P m i ec85815_5235_1_234 ec85815_5235_1_235 Bool.false Bool.false (ec85815_5235_1_452 P m i)

omit hf hc in
theorem ec85815_5235_1_458 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5235_1_252 P m i) (Nat.add ec85815_5235_1_209 ec85815_5235_1_179) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_450 P m i (ec85815_5235_1_417 P m i)

omit hf hc in
theorem ec85815_5235_1_459 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @Ne.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5235_1_252 P m i) (Nat.add ec85815_5235_1_174 ec85815_5235_1_218) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (hi : @Ne.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P)) ↦ ec85815_5235_1_426 P m i (ec85815_5235_1_451 P m i hi)

omit hf hc in
theorem ec85815_5235_1_461 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5235_1_252 P m i) (Nat.add ec85815_5235_1_202 ec85815_5235_1_223) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_348 P m i (ec85815_5235_1_458 P m i)

omit hf hc in
theorem ec85815_5235_1_462 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5235_1_252 P m i) ec85815_5235_1_238 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5235_1_252 P m i) (Nat.add ec85815_5235_1_233 ec85815_5235_1_238) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_257 P m i ec85815_5235_1_233 ec85815_5235_1_238 Bool.true Bool.true (ec85815_5235_1_461 P m i)

omit hf hc in
theorem ec85815_5235_1_463 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5235_1_252 P m i) (Nat.add ec85815_5235_1_234 ec85815_5235_1_235) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_453 P m i (ec85815_5235_1_449 P m i)

omit hf hc in
theorem ec85815_5526_1_1339 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), And (@LE.le.{0} Real Real.instLE (ec85815_5526_1_1019 P C f) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_5526_1_760 P) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_5526_1_1019 P C f) (ec85815_5526_1_760 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec85815_5526_1_1019 P C f) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec85815_5526_1_760 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_5526_1_1019 P C f) (ec85815_5526_1_760 P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_5526_1_1019 P C f) → @LE.le.{0} Real Real.instLE (ec85815_5526_1_1019 P C f) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_5526_1_1019 P C f) (ec85815_5526_1_760 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_5526_1_760 P) → @LE.le.{0} Real Real.instLE (ec85815_5526_1_760 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_5526_1_1019 P C f) (ec85815_5526_1_760 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_5526_1_1019 P C f) (ec85815_5526_1_760 P)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_5526_1_1019 P C f) (ec85815_5526_1_760 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_5526_1_1019 P C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_5526_1_760 P)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_5526_1_1019 P C f) (ec85815_5526_1_760 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_5526_1_1019 P C f) (ec85815_5526_1_760 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_5526_1_1019 P C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_5526_1_760 P)))))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec85815_5526_1_1019 P C f) (ec85815_5526_1_760 P)).2.2.2.2.2.2

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_PaddedPath
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0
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
@[reducible] noncomputable def ec27420_3653_1_183 :
    Nat :=
  Nat.add ec27420_3653_1_136 ec27420_3653_1_155

omit hy in
@[reducible] noncomputable def ec27420_3653_1_210 :
    Nat :=
  Nat.add ec27420_3653_1_183 ec27420_3653_1_187

omit hy in
@[reducible] noncomputable def ec27420_3653_1_218 :
    Nat :=
  Nat.add ec27420_3653_1_194 ec27420_3653_1_210

omit hy in
@[reducible] noncomputable def ec27420_3653_1_226 :
    Nat :=
  Nat.add ec27420_3653_1_209 ec27420_3653_1_218

omit hy in
@[reducible] noncomputable def ec27420_3653_1_245 :
    Nat :=
  Nat.add ec27420_3653_1_220 ec27420_3653_1_226

omit hy in
theorem ec27420_3653_1_314 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_3653_1_230 P) ec27420_3653_1_215 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_3653_1_230 P) (Nat.add ec27420_3653_1_193 ec27420_3653_1_215) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_3653_1_238 P ec27420_3653_1_193 ec27420_3653_1_215 Bool.false Bool.true (ec27420_3653_1_308 P)

omit hy in
theorem ec27420_3653_1_357 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_3653_1_230 P) (Nat.add ec27420_3653_1_184 ec27420_3653_1_142) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_3653_1_356 P ((ec27420_3653_1_89 P).2.2.2.2.2.2.2.2.2.2.1 (ec27420_3653_1_188 P))

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end


