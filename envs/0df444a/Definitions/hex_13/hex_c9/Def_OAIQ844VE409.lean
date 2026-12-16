-- Prove2me | Definitions.hex_13.hex_c9.Def_OAIQ844VE409
-- name    : OAIQ844VE409
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T22:28:08.617616+00:00
-- url     : https://prove2.me/theorems/13c921bb-53b2-5356-8f10-8c52e89a17ce
-- title:
--   Definitions bundle OAIQ844VE409 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 351 declarations of OpenAI's Lean: 133 definitions and 218 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_138`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_141`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_145`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_146`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_149`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_153`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_156`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_157`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_158`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_163`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_164`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_169`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_170`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_180`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_181`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_182`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_186`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_188`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_190`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_193`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_194`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_195`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_196`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_203`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_205`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_206`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_207`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_213`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_214`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_215`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_218`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_220`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_222`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_224`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_230`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_232`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_246`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_250`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_251`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_253` and 93 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_GluingCorrection`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/GluingCorrection.lean), [`EffectiveVojta_Jacobian_ShortRows`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ShortRows.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE399`, `OAIQ844VE400`, `OAIQ844VE401`, `OAIQ844VE402` and `OAIQ844VE403` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE414`, `OAIQ844VE416` and `OAIQ844VE417`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.TransferInstance
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.RCLike.Extend
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Finsupp.Option
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Sym.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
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
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.WittVector.Identities
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.Tactic.DeriveFintype
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_03.hex_12.Def_OAIQ844VE399
import Definitions.hex_1f.hex_e6.Def_OAIQ844VE400
import Definitions.hex_c9.hex_c1.Def_OAIQ844VE401
import Definitions.hex_fd.hex_ce.Def_OAIQ844VE402
import Definitions.hex_ab.hex_ba.Def_OAIQ844VE403

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_GluingCorrection
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instIsOrderedAddMonoid _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instSMulR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraQR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Correction of jet discrepancies

After digit substitution, split the discrepancy multipliers by the exponent
of the base slot. Adjust the coefficient at the threshold so that the
low-degree part vanishes at the target. Subtract that part times the
corresponding discrepancy factor. On jets the remainder has the full
prescribed factor by the splitting and the two-scale discrepancy identities.

The energy bounds are independent of the digit parameter `K`.
-/

noncomputable section
namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing

open OAI.NumberTheory.ABC.Witt MvPolynomial Filter

variable {B K H : ℝ}

namespace Augmented

variable (a : Augmented B K H) {p : ℕ} [Fact p.Prime]

local notation "R" => WP (Option a.ι) a.s (ZMod p)
local notation "S" => WP a.Axis a.s (ZMod p)
local notation "Q" => lastWeight p a.s
local notation "smallFac" => basePower p a.s (some a.d)
local notation "largeFac" => basePower p a.s none ^ a.L * smallFac

/-! ## Digit substitution -/

/-! ## Degree and energy bounds -/

variable (g : Scale B K H)
include g

local notation "goalLow" => (a.T - 1 / B ^ 3) * K
local notation "goalHigh" => B ^ 3 * K

section
variable {f : WP (Option a.ι) a.s (ZMod p)} (hf : Deg (wt p) (B * lastWeight p a.s) f)
include hf

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_138 :
    Nat :=
  ec73929_4268_1_135 (nat_lit 1)

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_141 :
    Nat :=
  ec73929_4268_1_137 (nat_lit 1)

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_145 :
    Nat :=
  ec73929_4268_1_137 ec73929_4268_1_9

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_146 :
    Nat :=
  Nat.add (nat_lit 0) ec73929_4268_1_141

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_149 :
    Nat :=
  ec73929_4268_1_135 ec73929_4268_1_9

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_153 :
    Nat :=
  ec73929_4268_1_137 ec73929_4268_1_28

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_156 :
    Nat :=
  Nat.mul (nat_lit 594) ec73929_4268_1_149

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_157 :
    Nat :=
  Nat.mul (nat_lit 2) ec73929_4268_1_145

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_158 :
    Nat :=
  ec73929_4268_1_5 ec73929_4268_1_146

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_163 :
    Nat :=
  ec73929_4268_1_135 ec73929_4268_1_43

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_164 :
    Nat :=
  ec73929_4268_1_137 ec73929_4268_1_43

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_169 :
    Nat :=
  ec73929_4268_1_135 ec73929_4268_1_57

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_170 :
    Nat :=
  ec73929_4268_1_137 ec73929_4268_1_57

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_180 :
    Nat :=
  ec73929_4268_1_137 ec73929_4268_1_65

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_181 :
    Nat :=
  ec73929_4268_1_135 ec73929_4268_1_65

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_182 :
    Nat :=
  ec73929_4268_1_137 ec73929_4268_1_82

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_186 :
    Nat :=
  ec73929_4268_1_135 ec73929_4268_1_82

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_188 :
    Nat :=
  ec73929_4268_1_135 ec73929_4268_1_89

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_190 :
    Nat :=
  ec73929_4268_1_137 ec73929_4268_1_89

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_193 :
    Nat :=
  Nat.mul (nat_lit 3) ec73929_4268_1_188

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_194 :
    Nat :=
  ec73929_4268_1_135 ec73929_4268_1_96

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_195 :
    Nat :=
  ec73929_4268_1_137 ec73929_4268_1_96

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_196 :
    Nat :=
  Nat.mul (nat_lit 2) ec73929_4268_1_190

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_203 :
    Nat :=
  ec73929_4268_1_135 ec73929_4268_1_106

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_205 :
    Nat :=
  ec73929_4268_1_137 ec73929_4268_1_106

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_206 :
    Nat :=
  ec73929_4268_1_135 ec73929_4268_1_115

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_207 :
    Nat :=
  ec73929_4268_1_137 ec73929_4268_1_115

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_213 :
    Nat :=
  ec73929_4268_1_137 ec73929_4268_1_122

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_214 :
    Nat :=
  Nat.mul (nat_lit 10) ec73929_4268_1_206

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_215 :
    Nat :=
  ec73929_4268_1_135 ec73929_4268_1_122

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_218 :
    Nat :=
  ec73929_4268_1_137 ec73929_4268_1_125

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_220 :
    Nat :=
  ec73929_4268_1_135 ec73929_4268_1_125

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_222 :
    Nat :=
  Nat.mul (nat_lit 10) ec73929_4268_1_220

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_224 :
    Nat :=
  Nat.mul (nat_lit 256) ec73929_4268_1_218

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_230 :
    Nat :=
  Nat.add ec73929_4268_1_138 ec73929_4268_1_145

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_232 :
    Nat :=
  ec73929_4268_1_5 ec73929_4268_1_230

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_246 :
    Nat :=
  Nat.add ec73929_4268_1_163 ec73929_4268_1_169

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_250 :
    Nat :=
  Nat.add ec73929_4268_1_170 ec73929_4268_1_182

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_251 :
    Nat :=
  Nat.add ec73929_4268_1_149 ec73929_4268_1_207

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_253 :
    Nat :=
  Nat.add ec73929_4268_1_193 ec73929_4268_1_164

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_257 :
    Nat :=
  ec73929_4268_1_4 ec73929_4268_1_251

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_258 :
    Nat :=
  ec73929_4268_1_1 ec73929_4268_1_253

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_261 :
    Nat :=
  Nat.add ec73929_4268_1_186 ec73929_4268_1_196

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_263 :
    Nat :=
  Nat.add ec73929_4268_1_156 ec73929_4268_1_224

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_264 :
    Nat :=
  Nat.add ec73929_4268_1_194 ec73929_4268_1_190

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_265 :
    Nat :=
  ec73929_4268_1_1 ec73929_4268_1_261

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_268 :
    Nat :=
  ec73929_4268_1_1 ec73929_4268_1_264

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_269 :
    Nat :=
  ec73929_4268_1_2 ec73929_4268_1_263

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_270 :
    Nat :=
  Nat.add ec73929_4268_1_203 ec73929_4268_1_195

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_273 :
    Nat :=
  ec73929_4268_1_1 ec73929_4268_1_270

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_275 :
    Nat :=
  Nat.add ec73929_4268_1_158 ec73929_4268_1_232

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_279 :
    Nat :=
  Nat.add ec73929_4268_1_214 ec73929_4268_1_215

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_280 :
    Nat :=
  Nat.add ec73929_4268_1_222 ec73929_4268_1_213

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_282 :
    Nat :=
  Nat.add ec73929_4268_1_246 ec73929_4268_1_153

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_284 :
    Nat :=
  ec73929_4268_1_1 ec73929_4268_1_282

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_285 :
    Nat :=
  ec73929_4268_1_1 ec73929_4268_1_280

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_288 :
    Nat :=
  Nat.add ec73929_4268_1_181 ec73929_4268_1_250

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_289 :
    Nat :=
  ec73929_4268_1_1 ec73929_4268_1_288

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_293 :
    Nat :=
  Nat.add ec73929_4268_1_279 ec73929_4268_1_205

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_295 :
    Nat :=
  ec73929_4268_1_1 ec73929_4268_1_293

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_304 :
    Nat :=
  Nat.add ec73929_4268_1_265 ec73929_4268_1_273

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_311 :
    Nat :=
  Nat.add ec73929_4268_1_269 ec73929_4268_1_275

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_316 :
    Nat :=
  Nat.add ec73929_4268_1_257 ec73929_4268_1_285

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_320 :
    Nat :=
  Nat.add ec73929_4268_1_284 ec73929_4268_1_289

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_324 :
    Nat :=
  Nat.add ec73929_4268_1_258 ec73929_4268_1_304

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_330 :
    Nat :=
  Nat.add ec73929_4268_1_268 ec73929_4268_1_320

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_345 :
    Nat :=
  Nat.add ec73929_4268_1_295 ec73929_4268_1_316

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_353 :
    ∀ (B K : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4268_1_352 B K) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4268_1_352 B K) (Nat.mul (Nat.succ n) k) s :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec73929_4268_1_352 B K)

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_354 :
    ∀ (B K x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73929_4268_1_352 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73929_4268_1_352 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73929_4268_1_352 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec73929_4268_1_352 B K)

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_355 :
    ∀ (B K x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73929_4268_1_352 B K) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73929_4268_1_352 B K) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73929_4268_1_352 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec73929_4268_1_352 B K)

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_356 :
    ∀ (B K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73929_4268_1_352 B K) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73929_4268_1_352 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec73929_4268_1_352 B K)

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_357 :
    ∀ (B K x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73929_4268_1_352 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73929_4268_1_352 B K) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4268_1_352 B K) (Nat.add k l) Bool.false :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec73929_4268_1_352 B K)

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_358 :
    ∀ (B K : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4268_1_352 B K) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4268_1_352 B K) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4268_1_352 B K) (Nat.add k l) (Bool.or s t) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec73929_4268_1_352 B K)

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_359 :
    ∀ (B K x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73929_4268_1_352 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73929_4268_1_352 B K) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4268_1_352 B K) (Nat.add k l) Bool.false :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec73929_4268_1_352 B K)

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_360 :
    ∀ (B K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73929_4268_1_352 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73929_4268_1_352 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec73929_4268_1_352 B K)

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_361 :
    ∀ (B K x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73929_4268_1_352 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73929_4268_1_352 B K) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4268_1_352 B K) (Nat.add k l) Bool.false :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec73929_4268_1_352 B K)

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_362 :
    Nat :=
  Nat.add ec73929_4268_1_311 ec73929_4268_1_324

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_363 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec73929_4268_1_64 (ec73929_4268_1_302 B K)) (ec73929_4268_1_129 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73929_4268_1_64 ec73929_4268_1_56) :=
  fun (B K : Real) ↦ ec73929_4268_1_309 B K ec73929_4268_1_56 (ec73929_4268_1_129 B K) (ec73929_4268_1_292 B K) (ec73929_4268_1_308 B K)

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_366 :
    Nat :=
  Nat.add ec73929_4268_1_345 ec73929_4268_1_330

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_386 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48848) ec73929_4268_1_125 (ec73929_4268_1_327 B K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec73929_4268_1_111) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73929_4268_1_125 ec73929_4268_1_82) :=
  fun (B K : Real) ↦ ec73929_4268_1_334 B K ec73929_4268_1_82 ec73929_4268_1_111 (ec73929_4268_1_294 B K) (ec73929_4268_1_383 B K)

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_390 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48848) ec73929_4268_1_132 (ec73929_4268_1_346 B K)) (ec73929_4268_1_12 B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73929_4268_1_132 ec73929_4268_1_89) :=
  fun (B K : Real) ↦ ec73929_4268_1_351 B K ec73929_4268_1_89 (ec73929_4268_1_12 B) (ec73929_4268_1_306 B K) (ec73929_4268_1_387 B K)

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_391 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48848) ec73929_4268_1_125 (ec73929_4268_1_327 B K)) (ec73929_4268_1_12 B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73929_4268_1_125 ec73929_4268_1_57) :=
  fun (B K : Real) ↦ ec73929_4268_1_335 B K ec73929_4268_1_57 (ec73929_4268_1_12 B) (ec73929_4268_1_262 B K) (ec73929_4268_1_388 B K)

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_401 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48848) ec73929_4268_1_132 (ec73929_4268_1_346 B K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec73929_4268_1_111) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73929_4268_1_132 ec73929_4268_1_9) :=
  fun (B K : Real) ↦ ec73929_4268_1_349 B K ec73929_4268_1_9 ec73929_4268_1_111 ec73929_4268_1_66 (ec73929_4268_1_400 B K)

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_403 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48848) ec73929_4268_1_132 (ec73929_4268_1_346 B K)) ec73929_4268_1_111 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73929_4268_1_132 ec73929_4268_1_9) :=
  fun (B K : Real) ↦ ec73929_4268_1_351 B K ec73929_4268_1_9 ec73929_4268_1_111 ec73929_4268_1_66 (ec73929_4268_1_400 B K)

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_404 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4268_1_352 B K) ec73929_4268_1_232 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4268_1_352 B K) (Nat.add ec73929_4268_1_158 ec73929_4268_1_232) (Bool.or Bool.true Bool.false) :=
  fun (B K : Real) ↦ ec73929_4268_1_358 B K ec73929_4268_1_158 ec73929_4268_1_232 Bool.true Bool.false (ec73929_4268_1_353 B K ec73929_4268_1_146 Bool.true (nat_lit 3993) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec73929_4268_1_352 B K) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec73929_4268_1_35 (nat_lit 0) ec73929_4268_1_141 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec73929_4268_1_352 B K)) (ec73929_4268_1_351 B K (nat_lit 1) ec73929_4268_1_35 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 48848)) (ec73929_4268_1_402 B K)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_406 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4268_1_352 B K) (Nat.mul (Nat.succ (nat_lit 127)) ec73929_4268_1_293) Bool.false :=
  fun (B K : Real) ↦ ec73929_4268_1_353 B K ec73929_4268_1_293 Bool.false (nat_lit 127) (ec73929_4268_1_357 B K ec73929_4268_1_63 ec73929_4268_1_19 ec73929_4268_1_279 ec73929_4268_1_205 (ec73929_4268_1_354 B K ec73929_4268_1_39 ec73929_4268_1_16 ec73929_4268_1_214 ec73929_4268_1_215 (ec73929_4268_1_360 B K ec73929_4268_1_18 ec73929_4268_1_206 (nat_lit 10) (ec73929_4268_1_349 B K ec73929_4268_1_115 ec73929_4268_1_18 (ec73929_4268_1_326 B K) (ec73929_4268_1_379 B K))) (ec73929_4268_1_349 B K ec73929_4268_1_122 ec73929_4268_1_16 (ec73929_4268_1_328 B K) (ec73929_4268_1_370 B K))) (ec73929_4268_1_351 B K ec73929_4268_1_106 ec73929_4268_1_19 (ec73929_4268_1_323 B K) (ec73929_4268_1_381 B K)) ec73929_4268_1_74)

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_409 :
    ∀ (B K : Real), @LE.le.{0} Real Real.instLE ec73929_4268_1_119 ec73929_4268_1_41 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4268_1_352 B K) (Nat.add ec73929_4268_1_156 ec73929_4268_1_224) Bool.false :=
  fun (B K : Real) ↦ ec73929_4268_1_361 B K ec73929_4268_1_119 ec73929_4268_1_41 ec73929_4268_1_156 ec73929_4268_1_224 (ec73929_4268_1_360 B K ec73929_4268_1_111 ec73929_4268_1_149 (nat_lit 594) (ec73929_4268_1_401 B K)) (ec73929_4268_1_356 B K ec73929_4268_1_17 ec73929_4268_1_218 (nat_lit 256) (ec73929_4268_1_351 B K ec73929_4268_1_125 ec73929_4268_1_17 (ec73929_4268_1_344 B K) (ec73929_4268_1_350 B K)))

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_410 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4268_1_352 B K) (Nat.add ec73929_4268_1_156 ec73929_4268_1_224) Bool.false :=
  fun (B K : Real) ↦ ec73929_4268_1_409 B K ec73929_4268_1_78

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_413 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4268_1_352 B K) (Nat.add ec73929_4268_1_194 ec73929_4268_1_190) Bool.false :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec73929_4268_1_361 B K ec73929_4268_1_176 (ec73929_4268_1_12 B) ec73929_4268_1_194 ec73929_4268_1_190 (ec73929_4268_1_349 B K ec73929_4268_1_96 ec73929_4268_1_176 (ec73929_4268_1_318 B K) (ec73929_4268_1_384 B K)) (ec73929_4268_1_390 B K) (ec73929_4268_1_375 B K H g)

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_414 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4268_1_352 B K) ec73929_4268_1_316 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4268_1_352 B K) (Nat.add ec73929_4268_1_295 ec73929_4268_1_316) (Bool.or Bool.false Bool.false) :=
  fun (B K : Real) ↦ ec73929_4268_1_358 B K ec73929_4268_1_295 ec73929_4268_1_316 Bool.false Bool.false (ec73929_4268_1_406 B K)

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_415 :
    ∀ (B K : Real), @Eq.{1} Real (ec73929_4268_1_108 B) (ec73929_4268_1_33 B) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4268_1_352 B K) (Nat.add ec73929_4268_1_186 ec73929_4268_1_196) Bool.false :=
  fun (B K : Real) ↦ ec73929_4268_1_359 B K (ec73929_4268_1_108 B) (ec73929_4268_1_33 B) ec73929_4268_1_186 ec73929_4268_1_196 (ec73929_4268_1_349 B K ec73929_4268_1_82 (ec73929_4268_1_108 B) (ec73929_4268_1_297 B K) (ec73929_4268_1_389 B K)) (ec73929_4268_1_356 B K (ec73929_4268_1_12 B) ec73929_4268_1_190 (nat_lit 2) (ec73929_4268_1_390 B K))

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_416 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4268_1_352 B K) (Nat.add ec73929_4268_1_186 ec73929_4268_1_196) Bool.false :=
  fun (B K : Real) ↦ ec73929_4268_1_415 B K (ec73929_4268_1_77 B)

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_417 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4268_1_352 B K) (Nat.mul (Nat.succ (nat_lit 4)) ec73929_4268_1_263) Bool.false :=
  fun (B K : Real) ↦ ec73929_4268_1_353 B K ec73929_4268_1_263 Bool.false (nat_lit 4) (ec73929_4268_1_410 B K)

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_418 :
    ∀ (B K : Real), @Eq.{1} Real ec73929_4268_1_18 ec73929_4268_1_111 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4268_1_352 B K) (Nat.add ec73929_4268_1_149 ec73929_4268_1_207) Bool.false :=
  fun (B K : Real) ↦ ec73929_4268_1_357 B K ec73929_4268_1_111 ec73929_4268_1_18 ec73929_4268_1_149 ec73929_4268_1_207 (ec73929_4268_1_401 B K) (ec73929_4268_1_351 B K ec73929_4268_1_115 ec73929_4268_1_18 (ec73929_4268_1_326 B K) (ec73929_4268_1_379 B K))

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_419 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4268_1_352 B K) (Nat.add ec73929_4268_1_149 ec73929_4268_1_207) Bool.false :=
  fun (B K : Real) ↦ ec73929_4268_1_418 B K (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true)

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_420 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4268_1_333 B K) (Nat.add ec73929_4268_1_175 ec73929_4268_1_161) Bool.false :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec73929_4268_1_341 B K ec73929_4268_1_176 (ec73929_4268_1_12 B) ec73929_4268_1_175 ec73929_4268_1_161 (ec73929_4268_1_334 B K ec73929_4268_1_65 ec73929_4268_1_176 (ec73929_4268_1_278 B K) (ec73929_4268_1_385 B K)) (ec73929_4268_1_391 B K) (ec73929_4268_1_375 B K H g)

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_424 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4268_1_352 B K) (Nat.mul (Nat.succ (nat_lit 127)) ec73929_4268_1_264) Bool.false :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec73929_4268_1_353 B K ec73929_4268_1_264 Bool.false (nat_lit 127) (ec73929_4268_1_413 B K H g)

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_425 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4268_1_352 B K) (Nat.mul (Nat.succ (nat_lit 127)) ec73929_4268_1_261) Bool.false :=
  fun (B K : Real) ↦ ec73929_4268_1_353 B K ec73929_4268_1_261 Bool.false (nat_lit 127) (ec73929_4268_1_416 B K)

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_426 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4268_1_352 B K) (Nat.mul (Nat.succ (nat_lit 1279)) ec73929_4268_1_251) Bool.false :=
  fun (B K : Real) ↦ ec73929_4268_1_353 B K ec73929_4268_1_251 Bool.false (nat_lit 1279) (ec73929_4268_1_419 B K)

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_427 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4268_1_352 B K) ec73929_4268_1_275 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4268_1_352 B K) (Nat.add ec73929_4268_1_269 ec73929_4268_1_275) (Bool.or Bool.false Bool.true) :=
  fun (B K : Real) ↦ ec73929_4268_1_358 B K ec73929_4268_1_269 ec73929_4268_1_275 Bool.false Bool.true (ec73929_4268_1_417 B K)

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_428 :
    ∀ (B K : Real), @LE.le.{0} Real Real.instLE (ec73929_4268_1_136 B K) (ec73929_4268_1_12 B) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4268_1_333 B K) (Nat.add ec73929_4268_1_131 ec73929_4268_1_161) Bool.false :=
  fun (B K : Real) ↦ ec73929_4268_1_341 B K (ec73929_4268_1_136 B K) (ec73929_4268_1_12 B) ec73929_4268_1_131 ec73929_4268_1_161 (ec73929_4268_1_334 B K (nat_lit 1) (ec73929_4268_1_136 B K) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 48848)) (ec73929_4268_1_397 B K)) (ec73929_4268_1_391 B K)

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_429 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4268_1_333 B K) (Nat.mul (Nat.succ (nat_lit 127)) ec73929_4268_1_244) Bool.false :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec73929_4268_1_340 B K ec73929_4268_1_244 Bool.false (nat_lit 127) (ec73929_4268_1_420 B K H g)

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_431 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4268_1_352 B K) ec73929_4268_1_273 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4268_1_352 B K) (Nat.add ec73929_4268_1_265 ec73929_4268_1_273) (Bool.or Bool.false Bool.false) :=
  fun (B K : Real) ↦ ec73929_4268_1_358 B K ec73929_4268_1_265 ec73929_4268_1_273 Bool.false Bool.false (ec73929_4268_1_425 B K)

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_432 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4268_1_352 B K) ec73929_4268_1_285 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4268_1_352 B K) (Nat.add ec73929_4268_1_257 ec73929_4268_1_285) (Bool.or Bool.false Bool.false) :=
  fun (B K : Real) ↦ ec73929_4268_1_358 B K ec73929_4268_1_257 ec73929_4268_1_285 Bool.false Bool.false (ec73929_4268_1_426 B K)

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_433 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4268_1_352 B K) ec73929_4268_1_320 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4268_1_352 B K) (Nat.add ec73929_4268_1_268 ec73929_4268_1_320) (Bool.or Bool.false Bool.false) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec73929_4268_1_358 B K ec73929_4268_1_268 ec73929_4268_1_320 Bool.false Bool.false (ec73929_4268_1_424 B K H g)

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_434 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4268_1_333 B K) ec73929_4268_1_259 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4268_1_333 B K) (Nat.add ec73929_4268_1_248 ec73929_4268_1_259) (Bool.or Bool.false Bool.false) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec73929_4268_1_338 B K ec73929_4268_1_248 ec73929_4268_1_259 Bool.false Bool.false (ec73929_4268_1_429 B K H g)

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_435 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73929_4268_1_352 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73929_4268_1_15 K) (ec73929_4268_1_108 B)) (Nat.add ec73929_4268_1_170 ec73929_4268_1_182) :=
  fun (B K : Real) ↦ ec73929_4268_1_355 B K (ec73929_4268_1_15 K) (ec73929_4268_1_108 B) ec73929_4268_1_170 ec73929_4268_1_182 (ec73929_4268_1_351 B K ec73929_4268_1_57 (ec73929_4268_1_15 K) (ec73929_4268_1_277 B K) (ec73929_4268_1_396 B K)) (ec73929_4268_1_351 B K ec73929_4268_1_82 (ec73929_4268_1_108 B) (ec73929_4268_1_297 B K) (ec73929_4268_1_389 B K))

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_437 :
    ∀ (B K : Real), @Eq.{1} Real (ec73929_4268_1_109 B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec73929_4268_1_12 B)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4268_1_352 B K) (Nat.add ec73929_4268_1_193 ec73929_4268_1_164) Bool.false :=
  fun (B K : Real) ↦ ec73929_4268_1_357 B K (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec73929_4268_1_12 B)) (ec73929_4268_1_109 B) ec73929_4268_1_193 ec73929_4268_1_164 (ec73929_4268_1_360 B K (ec73929_4268_1_12 B) ec73929_4268_1_188 (nat_lit 3) (ec73929_4268_1_349 B K ec73929_4268_1_89 (ec73929_4268_1_12 B) (ec73929_4268_1_306 B K) (ec73929_4268_1_387 B K))) (ec73929_4268_1_351 B K ec73929_4268_1_43 (ec73929_4268_1_109 B) (ec73929_4268_1_240 B K) (ec73929_4268_1_398 B K))

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_438 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4268_1_352 B K) (Nat.add ec73929_4268_1_193 ec73929_4268_1_164) Bool.false :=
  fun (B K : Real) ↦ ec73929_4268_1_437 B K (ec73929_4268_1_69 B).2.1

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_439 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4268_1_352 B K) (Nat.mul (Nat.succ (nat_lit 127)) ec73929_4268_1_253) Bool.false :=
  fun (B K : Real) ↦ ec73929_4268_1_353 B K ec73929_4268_1_253 Bool.false (nat_lit 127) (ec73929_4268_1_438 B K)

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_440 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4268_1_333 B K) (Nat.add ec73929_4268_1_260 ec73929_4268_1_274) (Bool.or Bool.false Bool.false) :=
  fun (B K : Real) ↦ ec73929_4268_1_338 B K ec73929_4268_1_260 ec73929_4268_1_274 Bool.false Bool.false (ec73929_4268_1_340 B K ec73929_4268_1_255 Bool.false (nat_lit 1279) (ec73929_4268_1_342 B K ec73929_4268_1_111 ec73929_4268_1_18 ec73929_4268_1_179 ec73929_4268_1_191 (ec73929_4268_1_386 B K) (ec73929_4268_1_335 B K ec73929_4268_1_96 ec73929_4268_1_18 (ec73929_4268_1_317 B K) (ec73929_4268_1_380 B K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true))) (ec73929_4268_1_340 B K ec73929_4268_1_272 Bool.false (nat_lit 127) (ec73929_4268_1_342 B K ec73929_4268_1_40 ec73929_4268_1_16 ec73929_4268_1_211 ec73929_4268_1_197 (ec73929_4268_1_337 B K ec73929_4268_1_17 ec73929_4268_1_202 (nat_lit 10) (ec73929_4268_1_334 B K ec73929_4268_1_115 ec73929_4268_1_17 (ec73929_4268_1_322 B K) (ec73929_4268_1_368 B K))) (ec73929_4268_1_335 B K ec73929_4268_1_106 ec73929_4268_1_16 (ec73929_4268_1_321 B K) (ec73929_4268_1_373 B K)) ec73929_4268_1_50))

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_441 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4268_1_352 B K) ec73929_4268_1_304 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4268_1_352 B K) (Nat.add ec73929_4268_1_258 ec73929_4268_1_304) (Bool.or Bool.false Bool.false) :=
  fun (B K : Real) ↦ ec73929_4268_1_358 B K ec73929_4268_1_258 ec73929_4268_1_304 Bool.false Bool.false (ec73929_4268_1_439 B K)

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_442 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73929_4268_1_352 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73929_4268_1_109 B) (ec73929_4268_1_15 K))) (Nat.add ec73929_4268_1_163 ec73929_4268_1_169) :=
  fun (B K : Real) ↦ ec73929_4268_1_354 B K (ec73929_4268_1_109 B) (ec73929_4268_1_15 K) ec73929_4268_1_163 ec73929_4268_1_169 (ec73929_4268_1_349 B K ec73929_4268_1_43 (ec73929_4268_1_109 B) (ec73929_4268_1_240 B K) (ec73929_4268_1_398 B K)) (ec73929_4268_1_349 B K ec73929_4268_1_57 (ec73929_4268_1_15 K) (ec73929_4268_1_277 B K) (ec73929_4268_1_396 B K))

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_445 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73929_4268_1_352 B K) (ec73929_4268_1_134 B K) ec73929_4268_1_153 → @Eq.{1} Real (ec73929_4268_1_134 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73929_4268_1_109 B) (ec73929_4268_1_15 K)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4268_1_352 B K) (Nat.add ec73929_4268_1_246 ec73929_4268_1_153) Bool.false :=
  fun (B K : Real) ↦ ec73929_4268_1_357 B K (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73929_4268_1_109 B) (ec73929_4268_1_15 K)) (ec73929_4268_1_134 B K) ec73929_4268_1_246 ec73929_4268_1_153 (ec73929_4268_1_442 B K)

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_446 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73929_4268_1_352 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73929_4268_1_136 B K) ec73929_4268_1_120) (Nat.add ec73929_4268_1_180 ec73929_4268_1_157) :=
  fun (B K : Real) ↦ ec73929_4268_1_355 B K (ec73929_4268_1_136 B K) ec73929_4268_1_120 ec73929_4268_1_180 ec73929_4268_1_157 (ec73929_4268_1_351 B K ec73929_4268_1_65 (ec73929_4268_1_136 B K) (ec73929_4268_1_287 B K) (ec73929_4268_1_394 B K)) (ec73929_4268_1_356 B K ec73929_4268_1_111 ec73929_4268_1_145 (nat_lit 2) (ec73929_4268_1_403 B K))

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_449 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48848) ec73929_4268_1_132 (ec73929_4268_1_346 B K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec73929_4268_1_134 B K)) (ec73929_4268_1_135 ec73929_4268_1_28) → ∀ (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 48848) ec73929_4268_1_132 (Nat.add (Nat.add ec73929_4268_1_362 ec73929_4268_1_366) (Nat.mul (Nat.succ n) (Nat.add (ec73929_4268_1_135 ec73929_4268_1_28) (Nat.add ec73929_4268_1_180 ec73929_4268_1_157))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48848) ec73929_4268_1_132 (ec73929_4268_1_346 B K)) (Nat.add ec73929_4268_1_362 ec73929_4268_1_366) Bool.true → @LT.lt.{0} Real Real.instLT (ec73929_4268_1_216 B K) (ec73929_4268_1_134 B K) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 48848) ec73929_4268_1_132 (ec73929_4268_1_346 B K) (Nat.add ec73929_4268_1_362 ec73929_4268_1_366) (ec73929_4268_1_216 B K) (ec73929_4268_1_134 B K) (Nat.add ec73929_4268_1_180 ec73929_4268_1_157) (ec73929_4268_1_135 ec73929_4268_1_28) (ec73929_4268_1_446 B K)

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_450 :
    ∀ (B K : Real), @Eq.{1} Real ec73929_4268_1_111 ec73929_4268_1_35 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4268_1_352 B K) (Nat.add ec73929_4268_1_138 ec73929_4268_1_145) Bool.false :=
  fun (B K : Real) ↦ ec73929_4268_1_357 B K ec73929_4268_1_35 ec73929_4268_1_111 ec73929_4268_1_138 ec73929_4268_1_145 (ec73929_4268_1_349 B K (nat_lit 1) ec73929_4268_1_35 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 48848)) (ec73929_4268_1_402 B K)) (ec73929_4268_1_403 B K)

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_451 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4268_1_352 B K) (Nat.add ec73929_4268_1_138 ec73929_4268_1_145) Bool.false :=
  fun (B K : Real) ↦ ec73929_4268_1_450 B K ec73929_4268_1_150

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_453 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4268_1_352 B K) (Nat.add ec73929_4268_1_257 ec73929_4268_1_285) (Bool.or Bool.false Bool.false) :=
  fun (B K : Real) ↦ ec73929_4268_1_432 B K (ec73929_4268_1_353 B K ec73929_4268_1_280 Bool.false (nat_lit 127) (ec73929_4268_1_357 B K ec73929_4268_1_40 ec73929_4268_1_16 ec73929_4268_1_222 ec73929_4268_1_213 (ec73929_4268_1_360 B K ec73929_4268_1_17 ec73929_4268_1_220 (nat_lit 10) (ec73929_4268_1_349 B K ec73929_4268_1_125 ec73929_4268_1_17 (ec73929_4268_1_344 B K) (ec73929_4268_1_350 B K))) (ec73929_4268_1_351 B K ec73929_4268_1_122 ec73929_4268_1_16 (ec73929_4268_1_328 B K) (ec73929_4268_1_370 B K)) ec73929_4268_1_50))

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_454 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4268_1_352 B K) (Nat.mul (Nat.succ (nat_lit 3993)) ec73929_4268_1_230) Bool.false :=
  fun (B K : Real) ↦ ec73929_4268_1_353 B K ec73929_4268_1_230 Bool.false (nat_lit 3993) (ec73929_4268_1_451 B K)

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_455 :
    ∀ (B K : Real), @Eq.{1} Real (ec73929_4268_1_136 B K) (ec73929_4268_1_123 B K) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4268_1_352 B K) (Nat.add ec73929_4268_1_181 ec73929_4268_1_250) Bool.false :=
  fun (B K : Real) ↦ ec73929_4268_1_359 B K (ec73929_4268_1_136 B K) (ec73929_4268_1_123 B K) ec73929_4268_1_181 ec73929_4268_1_250 (ec73929_4268_1_349 B K ec73929_4268_1_65 (ec73929_4268_1_136 B K) (ec73929_4268_1_287 B K) (ec73929_4268_1_394 B K)) (ec73929_4268_1_435 B K)

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_456 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4268_1_333 B K) (Nat.add ec73929_4268_1_248 ec73929_4268_1_259) (Bool.or Bool.false Bool.false) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec73929_4268_1_434 B K H g (ec73929_4268_1_340 B K ec73929_4268_1_256 Bool.false (nat_lit 127) (ec73929_4268_1_341 B K ec73929_4268_1_49 (ec73929_4268_1_15 K) ec73929_4268_1_152 ec73929_4268_1_208 (ec73929_4268_1_334 B K ec73929_4268_1_43 ec73929_4268_1_49 (ec73929_4268_1_239 B K) (ec73929_4268_1_392 B K)) (ec73929_4268_1_335 B K ec73929_4268_1_122 (ec73929_4268_1_15 K) (ec73929_4268_1_325 B K) (ec73929_4268_1_332 B K)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true ec73929_4268_1_35 K (ec73929_4268_1_23 B K H g) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)))

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_457 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4268_1_333 B K) ec73929_4268_1_301 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4268_1_333 B K) (Nat.add ec73929_4268_1_298 ec73929_4268_1_301) (Bool.or Bool.false Bool.false) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec73929_4268_1_338 B K ec73929_4268_1_298 ec73929_4268_1_301 Bool.false Bool.false (ec73929_4268_1_456 B K H g)

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_458 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4268_1_352 B K) (Nat.add ec73929_4268_1_181 ec73929_4268_1_250) Bool.false :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec73929_4268_1_455 B K (ec73929_4268_1_378 B K H g)

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_459 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4268_1_352 B K) (Nat.add ec73929_4268_1_265 ec73929_4268_1_273) (Bool.or Bool.false Bool.false) :=
  fun (B K : Real) ↦ ec73929_4268_1_431 B K (ec73929_4268_1_353 B K ec73929_4268_1_270 Bool.false (nat_lit 127) (ec73929_4268_1_357 B K ec73929_4268_1_19 ec73929_4268_1_176 ec73929_4268_1_203 ec73929_4268_1_195 (ec73929_4268_1_349 B K ec73929_4268_1_106 ec73929_4268_1_19 (ec73929_4268_1_323 B K) (ec73929_4268_1_381 B K)) (ec73929_4268_1_351 B K ec73929_4268_1_96 ec73929_4268_1_176 (ec73929_4268_1_318 B K) (ec73929_4268_1_384 B K)) ec73929_4268_1_238))

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_461 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4268_1_352 B K) (Nat.mul (Nat.succ (nat_lit 127)) ec73929_4268_1_288) Bool.false :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec73929_4268_1_353 B K ec73929_4268_1_288 Bool.false (nat_lit 127) (ec73929_4268_1_458 B K H g)

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_462 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4268_1_333 B K) (Nat.add ec73929_4268_1_271 ec73929_4268_1_245) (Bool.or Bool.false Bool.true) :=
  fun (B K : Real) ↦ ec73929_4268_1_338 B K ec73929_4268_1_271 ec73929_4268_1_245 Bool.false Bool.true (ec73929_4268_1_340 B K ec73929_4268_1_266 Bool.false (nat_lit 4) (ec73929_4268_1_341 B K ec73929_4268_1_119 ec73929_4268_1_41 ec73929_4268_1_185 ec73929_4268_1_210 (ec73929_4268_1_337 B K ec73929_4268_1_111 ec73929_4268_1_179 (nat_lit 594) (ec73929_4268_1_386 B K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec73929_4268_1_333 B K) ec73929_4268_1_17 ec73929_4268_1_201 (nat_lit 256) (ec73929_4268_1_335 B K ec73929_4268_1_115 ec73929_4268_1_17 (ec73929_4268_1_322 B K) (ec73929_4268_1_368 B K))) ec73929_4268_1_78)) (ec73929_4268_1_443 B K)

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_463 :
    ∀ (B K : Real), @Eq.{1} Real (ec73929_4268_1_134 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73929_4268_1_109 B) (ec73929_4268_1_15 K)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4268_1_352 B K) (Nat.add ec73929_4268_1_246 ec73929_4268_1_153) Bool.false :=
  fun (B K : Real) ↦ ec73929_4268_1_445 B K (ec73929_4268_1_351 B K ec73929_4268_1_28 (ec73929_4268_1_134 B K) ec73929_4268_1_171 (ec73929_4268_1_399 B K))

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_464 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4268_1_333 B K) ec73929_4268_1_319 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4268_1_333 B K) (Nat.add ec73929_4268_1_299 ec73929_4268_1_319) (Bool.or Bool.true Bool.false) :=
  fun (B K : Real) ↦ ec73929_4268_1_338 B K ec73929_4268_1_299 ec73929_4268_1_319 Bool.true Bool.false (ec73929_4268_1_462 B K)

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_465 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4268_1_352 B K) (Nat.add ec73929_4268_1_246 ec73929_4268_1_153) Bool.false :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec73929_4268_1_463 B K ((ec73929_4268_1_112 B K).2.2.2.2.2.2.2.2.2.2.1 (ec73929_4268_1_376 B K H g))

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_466 :
    ∀ (B K : Real) (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 48848) ec73929_4268_1_132 (Nat.add (Nat.add ec73929_4268_1_362 ec73929_4268_1_366) (Nat.mul (Nat.succ n) (Nat.add (ec73929_4268_1_135 ec73929_4268_1_28) (Nat.add ec73929_4268_1_180 ec73929_4268_1_157))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48848) ec73929_4268_1_132 (ec73929_4268_1_346 B K)) (Nat.add ec73929_4268_1_362 ec73929_4268_1_366) Bool.true → @LT.lt.{0} Real Real.instLT (ec73929_4268_1_216 B K) (ec73929_4268_1_134 B K) :=
  fun (B K : Real) ↦ ec73929_4268_1_449 B K (ec73929_4268_1_349 B K ec73929_4268_1_28 (ec73929_4268_1_134 B K) ec73929_4268_1_171 (ec73929_4268_1_399 B K))

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_467 :
    ∀ (B K : Real), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 48848) ec73929_4268_1_132 (Nat.add (Nat.add ec73929_4268_1_362 ec73929_4268_1_366) (Nat.mul (Nat.succ (nat_lit 127)) (Nat.add (ec73929_4268_1_135 ec73929_4268_1_28) (Nat.add ec73929_4268_1_180 ec73929_4268_1_157))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48848) ec73929_4268_1_132 (ec73929_4268_1_346 B K)) (Nat.add ec73929_4268_1_362 ec73929_4268_1_366) Bool.true → @LT.lt.{0} Real Real.instLT (ec73929_4268_1_216 B K) (ec73929_4268_1_134 B K) :=
  fun (B K : Real) ↦ ec73929_4268_1_466 B K (nat_lit 127)

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_468 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48848) ec73929_4268_1_132 (ec73929_4268_1_346 B K)) (Nat.add ec73929_4268_1_362 ec73929_4268_1_366) Bool.true → @LT.lt.{0} Real Real.instLT (ec73929_4268_1_216 B K) (ec73929_4268_1_134 B K) :=
  fun (B K : Real) ↦ ec73929_4268_1_467 B K (@Eq.refl.{1} Bool Bool.true)

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_469 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4268_1_352 B K) (Nat.mul (Nat.succ (nat_lit 127)) ec73929_4268_1_282) Bool.false :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec73929_4268_1_353 B K ec73929_4268_1_282 Bool.false (nat_lit 127) (ec73929_4268_1_465 B K H g)

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_470 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4268_1_333 B K) (Nat.add ec73929_4268_1_291 ec73929_4268_1_303) (Bool.or Bool.false Bool.false) :=
  fun (B K : Real) ↦ ec73929_4268_1_412 B K (ec73929_4268_1_440 B K)

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_471 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4268_1_352 B K) ec73929_4268_1_289 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4268_1_352 B K) (Nat.add ec73929_4268_1_284 ec73929_4268_1_289) (Bool.or Bool.false Bool.false) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec73929_4268_1_358 B K ec73929_4268_1_284 ec73929_4268_1_289 Bool.false Bool.false (ec73929_4268_1_469 B K H g)

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_472 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4268_1_333 B K) ec73929_4268_1_343 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4268_1_333 B K) (Nat.add ec73929_4268_1_329 ec73929_4268_1_343) (Bool.or Bool.false Bool.false) :=
  fun (B K : Real) ↦ ec73929_4268_1_338 B K ec73929_4268_1_329 ec73929_4268_1_343 Bool.false Bool.false (ec73929_4268_1_470 B K)

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_473 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4268_1_352 B K) (Nat.add ec73929_4268_1_158 ec73929_4268_1_232) (Bool.or Bool.true Bool.false) :=
  fun (B K : Real) ↦ ec73929_4268_1_404 B K (ec73929_4268_1_454 B K)

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_474 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4268_1_352 B K) (Nat.add ec73929_4268_1_295 ec73929_4268_1_316) (Bool.or Bool.false Bool.false) :=
  fun (B K : Real) ↦ ec73929_4268_1_414 B K (ec73929_4268_1_453 B K)

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_475 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4268_1_352 B K) ec73929_4268_1_330 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4268_1_352 B K) (Nat.add ec73929_4268_1_345 ec73929_4268_1_330) (Bool.or Bool.false Bool.false) :=
  fun (B K : Real) ↦ ec73929_4268_1_358 B K ec73929_4268_1_345 ec73929_4268_1_330 Bool.false Bool.false (ec73929_4268_1_474 B K)

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_477 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4268_1_352 B K) (Nat.add ec73929_4268_1_258 ec73929_4268_1_304) (Bool.or Bool.false Bool.false) :=
  fun (B K : Real) ↦ ec73929_4268_1_441 B K (ec73929_4268_1_459 B K)

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_478 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4268_1_352 B K) (Nat.add ec73929_4268_1_269 ec73929_4268_1_275) (Bool.or Bool.false Bool.true) :=
  fun (B K : Real) ↦ ec73929_4268_1_427 B K (ec73929_4268_1_473 B K)

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_479 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4268_1_352 B K) ec73929_4268_1_324 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4268_1_352 B K) (Nat.add ec73929_4268_1_311 ec73929_4268_1_324) (Bool.or Bool.true Bool.false) :=
  fun (B K : Real) ↦ ec73929_4268_1_358 B K ec73929_4268_1_311 ec73929_4268_1_324 Bool.true Bool.false (ec73929_4268_1_478 B K)

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_480 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4268_1_352 B K) (Nat.add ec73929_4268_1_284 ec73929_4268_1_289) (Bool.or Bool.false Bool.false) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec73929_4268_1_471 B K H g (ec73929_4268_1_461 B K H g)

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_481 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4268_1_333 B K) (Nat.add ec73929_4268_1_299 ec73929_4268_1_319) (Bool.or Bool.true Bool.false) :=
  fun (B K : Real) ↦ ec73929_4268_1_464 B K (ec73929_4268_1_476 B K)

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_482 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4268_1_333 B K) ec73929_4268_1_365 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4268_1_333 B K) (Nat.add ec73929_4268_1_347 ec73929_4268_1_365) (Bool.or Bool.true Bool.false) :=
  fun (B K : Real) ↦ ec73929_4268_1_338 B K ec73929_4268_1_347 ec73929_4268_1_365 Bool.true Bool.false (ec73929_4268_1_481 B K)

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_483 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4268_1_352 B K) (Nat.add ec73929_4268_1_268 ec73929_4268_1_320) (Bool.or Bool.false Bool.false) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec73929_4268_1_433 B K H g (ec73929_4268_1_480 B K H g)

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_484 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4268_1_352 B K) (Nat.add ec73929_4268_1_311 ec73929_4268_1_324) (Bool.or Bool.true Bool.false) :=
  fun (B K : Real) ↦ ec73929_4268_1_479 B K (ec73929_4268_1_477 B K)

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_485 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4268_1_352 B K) ec73929_4268_1_366 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4268_1_352 B K) (Nat.add ec73929_4268_1_362 ec73929_4268_1_366) (Bool.or Bool.true Bool.false) :=
  fun (B K : Real) ↦ ec73929_4268_1_358 B K ec73929_4268_1_362 ec73929_4268_1_366 Bool.true Bool.false (ec73929_4268_1_484 B K)

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_486 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4268_1_352 B K) (Nat.add ec73929_4268_1_345 ec73929_4268_1_330) (Bool.or Bool.false Bool.false) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec73929_4268_1_475 B K (ec73929_4268_1_483 B K H g)

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_487 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4268_1_352 B K) (Nat.add ec73929_4268_1_362 ec73929_4268_1_366) (Bool.or Bool.true Bool.false) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec73929_4268_1_485 B K (ec73929_4268_1_486 B K H g)

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_488 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → @LT.lt.{0} Real Real.instLT (ec73929_4268_1_216 B K) (ec73929_4268_1_134 B K) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec73929_4268_1_468 B K (ec73929_4268_1_487 B K H g)

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_489 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec73929_4268_1_127 B K) (ec73929_4268_1_133 B K) → False :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec73929_4268_1_127 B K) (ec73929_4268_1_133 B K)) (ec73929_4268_1_134 B K) (ec73929_4268_1_216 B K) (ec73929_4268_1_26 (nat_lit 2) (ec73929_4268_1_127 B K) (ec73929_4268_1_129 B K) (ec73929_4268_1_376 B K H g)) (ec73929_4268_1_488 B K H g)

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_490 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → @LT.lt.{0} Real Real.instLT (ec73929_4268_1_133 B K) (ec73929_4268_1_127 B K) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec73929_4268_1_127 B K) (ec73929_4268_1_133 B K) (ec73929_4268_1_489 B K H g)

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_491 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4268_1_310 B K) (Nat.add ec73929_4268_1_121 ec73929_4268_1_107) Bool.true :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec73929_4268_1_313 B K (ec73929_4268_1_133 B K) (ec73929_4268_1_127 B K) ec73929_4268_1_121 ec73929_4268_1_107 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec73929_4268_1_310 B K) (ec73929_4268_1_129 B K) ec73929_4268_1_114 (nat_lit 4) (ec73929_4268_1_307 B K ec73929_4268_1_56 (ec73929_4268_1_129 B K) (ec73929_4268_1_292 B K) (ec73929_4268_1_308 B K))) (ec73929_4268_1_309 B K ec73929_4268_1_46 (ec73929_4268_1_127 B K) (ec73929_4268_1_281 B K) (ec73929_4268_1_364 B K)) (ec73929_4268_1_490 B K H g)

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_492 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4268_1_310 B K) (Nat.add ec73929_4268_1_225 ec73929_4268_1_189) (Bool.or Bool.false Bool.true) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec73929_4268_1_315 B K ec73929_4268_1_225 ec73929_4268_1_189 Bool.false Bool.true (ec73929_4268_1_314 B K ec73929_4268_1_219 Bool.false (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec73929_4268_1_310 B K) (ec73929_4268_1_160 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73929_4268_1_129 B K) B) ec73929_4268_1_95 ec73929_4268_1_165 (ec73929_4268_1_307 B K ec73929_4268_1_21 (ec73929_4268_1_160 B K) (ec73929_4268_1_234 B K) (ec73929_4268_1_367 B K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec73929_4268_1_310 B K) (ec73929_4268_1_129 B K) B ec73929_4268_1_116 ec73929_4268_1_80 (ec73929_4268_1_363 B K) (ec73929_4268_1_309 B K (nat_lit 1) B (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44)) (ec73929_4268_1_371 B K))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec73929_4268_1_129 B K) B))) (ec73929_4268_1_491 B K H g)

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_495 :
    ∀ (B K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec73929_4268_1_64 (ec73929_4268_1_302 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec73929_4268_1_64 (ec73929_4268_1_302 B K)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73929_4268_1_64 d) :=
  fun (B K : Real) ↦ ec73929_4268_1_309 B K

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_499 :
    ∀ (B K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec73929_4268_1_64 (ec73929_4268_1_302 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec73929_4268_1_64 (ec73929_4268_1_302 B K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73929_4268_1_64 d) :=
  fun (B K : Real) ↦ ec73929_4268_1_307 B K

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_502 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → Not (@LE.le.{0} Real Real.instLE (ec73929_4268_1_160 B K) (ec73929_4268_1_221 B K)) → False :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (h : Not (@LE.le.{0} Real Real.instLE (ec73929_4268_1_160 B K) (ec73929_4268_1_221 B K))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 48848) ec73929_4268_1_125 (ec73929_4268_1_327 B K) (Nat.add ec73929_4268_1_347 ec73929_4268_1_365) (ec73929_4268_1_482 B K (ec73929_4268_1_472 B K (ec73929_4268_1_457 B K H g (ec73929_4268_1_452 B K H g (ec73929_4268_1_340 B K ec73929_4268_1_231 Bool.false (nat_lit 127) (ec73929_4268_1_428 B K (ec73929_4268_1_26 (nat_lit 0) (ec73929_4268_1_497 B K) B (ec73929_4268_1_377 B K H g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 44) ec73929_4268_1_64 (ec73929_4268_1_302 B K) (Nat.add ec73929_4268_1_247 ec73929_4268_1_276) (ec73929_4268_1_497 B K) B ec73929_4268_1_116 (ec73929_4268_1_73 (nat_lit 1)) (ec73929_4268_1_363 B K) (ec73929_4268_1_499 B K (nat_lit 1) B (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44)) (ec73929_4268_1_371 B K)) (nat_lit 1) (@Eq.refl.{1} Bool Bool.true) Bool.true (ec73929_4268_1_494 B K ec73929_4268_1_247 ec73929_4268_1_276 Bool.true Bool.true (ec73929_4268_1_494 B K ec73929_4268_1_167 ec73929_4268_1_174 Bool.true Bool.false (ec73929_4268_1_314 B K ec73929_4268_1_155 Bool.true (nat_lit 1) (ec73929_4268_1_313 B K (ec73929_4268_1_496 B K) (ec73929_4268_1_500 B K) ec73929_4268_1_84 ec73929_4268_1_94 (ec73929_4268_1_499 B K ec73929_4268_1_11 (ec73929_4268_1_496 B K) (ec73929_4268_1_38 B) (ec73929_4268_1_498 B K)) (ec73929_4268_1_495 B K ec73929_4268_1_21 (ec73929_4268_1_500 B K) (ec73929_4268_1_234 B K) (ec73929_4268_1_367 B K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec73929_4268_1_500 B K) (ec73929_4268_1_221 B K) h))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec73929_4268_1_501 B K) (ec73929_4268_1_493 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec73929_4268_1_496 B K)) ec73929_4268_1_104 ec73929_4268_1_92 (ec73929_4268_1_499 B K ec73929_4268_1_46 (ec73929_4268_1_493 B K) (ec73929_4268_1_281 B K) (ec73929_4268_1_364 B K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec73929_4268_1_501 B K) (ec73929_4268_1_496 B K) ec73929_4268_1_87 (nat_lit 2) (ec73929_4268_1_495 B K ec73929_4268_1_11 (ec73929_4268_1_496 B K) (ec73929_4268_1_38 B) (ec73929_4268_1_498 B K))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec73929_4268_1_496 B K) (ec73929_4268_1_493 B K) Bool.false (nat_lit 1) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.right (ec73929_4268_1_493 B K) ec73929_4268_1_117 Bool.false (nat_lit 1) (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.inv ec73929_4268_1_105 Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2))))))) (ec73929_4268_1_492 B K H g)))))))))) (@Eq.refl.{1} Bool Bool.true)

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_503 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → @LE.le.{0} Real Real.instLE (ec73929_4268_1_160 B K) (ec73929_4268_1_221 B K) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ @Classical.byContradiction (@LE.le.{0} Real Real.instLE (ec73929_4268_1_160 B K) (ec73929_4268_1_221 B K)) (ec73929_4268_1_502 B K H g)

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_506 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (f : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a) (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0))) (@OAI.NumberTheory.ABC.Witt.wt.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) B (@Nat.cast.{0} Real Real.instNatCast (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.lastWeight p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a)))) f → @LE.le.{0} Real Real.instLE (ec73929_4268_1_200 B) (ec73929_4268_1_200 B) → @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_4268_1_29 B K H a) p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_4268_1_221 B K) (ec73929_4268_1_200 B) (@DFunLike.coe.{1, 1, 1} (@AlgHom.{0, 0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_4268_1_29 B K H a) (ZMod p) (ec73929_4268_1_55 p ec_h0)) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_4268_1_29 B K H a) (ZMod p) (ec73929_4268_1_55 p ec_h0)) (ec73929_4268_1_55 p ec_h0) (ec73929_4268_1_212 B K H a p ec_h0) (ec73929_4268_1_204 B K H a p ec_h0) (ec73929_4268_1_243 B K H a p ec_h0) (ec73929_4268_1_237 B K H a p ec_h0)) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_4268_1_29 B K H a) (ZMod p) (ec73929_4268_1_55 p ec_h0)) (fun (x : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_4268_1_29 B K H a) (ZMod p) (ec73929_4268_1_55 p ec_h0)) ↦ @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_4268_1_29 B K H a) (ZMod p) (ec73929_4268_1_55 p ec_h0)) (@AlgHom.funLike.{0, 0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_4268_1_29 B K H a) (ZMod p) (ec73929_4268_1_55 p ec_h0)) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_4268_1_29 B K H a) (ZMod p) (ec73929_4268_1_55 p ec_h0)) (ec73929_4268_1_55 p ec_h0) (ec73929_4268_1_212 B K H a p ec_h0) (ec73929_4268_1_204 B K H a p ec_h0) (ec73929_4268_1_243 B K H a p ec_h0) (ec73929_4268_1_237 B K H a p ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.pull B K H a p ec_h0) f) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (f : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a) (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (hf : @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0))) (@OAI.NumberTheory.ABC.Witt.wt.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) B (@Nat.cast.{0} Real Real.instNatCast (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.lastWeight p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a)))) f) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds.mono (ec73929_4268_1_29 B K H a) p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_4268_1_160 B K) (ec73929_4268_1_200 B) (ec73929_4268_1_221 B K) (ec73929_4268_1_200 B) (@DFunLike.coe.{1, 1, 1} (@AlgHom.{0, 0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_4268_1_29 B K H a) (ZMod p) (ec73929_4268_1_55 p ec_h0)) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_4268_1_29 B K H a) (ZMod p) (ec73929_4268_1_55 p ec_h0)) (ec73929_4268_1_55 p ec_h0) (ec73929_4268_1_212 B K H a p ec_h0) (ec73929_4268_1_204 B K H a p ec_h0) (ec73929_4268_1_243 B K H a p ec_h0) (ec73929_4268_1_237 B K H a p ec_h0)) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_4268_1_29 B K H a) (ZMod p) (ec73929_4268_1_55 p ec_h0)) (fun (x : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_4268_1_29 B K H a) (ZMod p) (ec73929_4268_1_55 p ec_h0)) ↦ @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_4268_1_29 B K H a) (ZMod p) (ec73929_4268_1_55 p ec_h0)) (@AlgHom.funLike.{0, 0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_4268_1_29 B K H a) (ZMod p) (ec73929_4268_1_55 p ec_h0)) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_4268_1_29 B K H a) (ZMod p) (ec73929_4268_1_55 p ec_h0)) (ec73929_4268_1_55 p ec_h0) (ec73929_4268_1_212 B K H a p ec_h0) (ec73929_4268_1_204 B K H a p ec_h0) (ec73929_4268_1_243 B K H a p ec_h0) (ec73929_4268_1_237 B K H a p ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.pull B K H a p ec_h0) f) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.cost B K H a p ec_h0 g f hf (ec73929_4268_1_98 B) (@Eq.mpr.{0} (@OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_4268_1_29 B K H a))) (ZMod p) (ec73929_4268_1_55 p ec_h0) (ec73929_4268_1_100 B K H a p) (ec73929_4268_1_45 (ec73929_4268_1_98 B) (ec73929_4268_1_61 B K H a p)) f) (@OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_4268_1_29 B K H a))) (ZMod p) (ec73929_4268_1_55 p ec_h0) (ec73929_4268_1_100 B K H a p) (ec73929_4268_1_45 (ec73929_4268_1_88 B) (ec73929_4268_1_61 B K H a p)) f) (@id.{0} (@Eq.{1} Prop (@OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_4268_1_29 B K H a))) (ZMod p) (ec73929_4268_1_55 p ec_h0) (ec73929_4268_1_100 B K H a p) (ec73929_4268_1_45 (ec73929_4268_1_98 B) (ec73929_4268_1_61 B K H a p)) f) (@OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_4268_1_29 B K H a))) (ZMod p) (ec73929_4268_1_55 p ec_h0) (ec73929_4268_1_100 B K H a p) (ec73929_4268_1_45 (ec73929_4268_1_88 B) (ec73929_4268_1_61 B K H a p)) f)) (@ec73929_4268_1_14 (ec73929_4268_1_98 B) (ec73929_4268_1_88 B) (fun (_a : Real) ↦ @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_4268_1_29 B K H a))) (ZMod p) (ec73929_4268_1_55 p ec_h0) (ec73929_4268_1_100 B K H a p) (ec73929_4268_1_45 _a (ec73929_4268_1_61 B K H a p)) f) (@sq.{0} Real Real.instMonoid B))) (@Eq.mpr.{0} (@OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_4268_1_29 B K H a))) (ZMod p) (ec73929_4268_1_55 p ec_h0) (ec73929_4268_1_100 B K H a p) (ec73929_4268_1_45 (ec73929_4268_1_88 B) (ec73929_4268_1_61 B K H a p)) f) (@OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_4268_1_29 B K H a))) (ZMod p) (ec73929_4268_1_55 p ec_h0) (ec73929_4268_1_100 B K H a p) (ec73929_4268_1_143 B K H a p) f) ((by (try delta MulOne.toMul MulOneClass.toMulOne Monoid.toMulOneClass Real.instMonoid); exact (@ec73929_4268_1_14 (ec73929_4268_1_59 (ec73929_4268_1_60 B B) (ec73929_4268_1_61 B K H a p)) (ec73929_4268_1_143 B K H a p) (fun (_a : Real) ↦ @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_4268_1_29 B K H a))) (ZMod p) (ec73929_4268_1_55 p ec_h0) (ec73929_4268_1_100 B K H a p) _a f) (@mul_assoc.{0} Real Real.instSemigroup B B (ec73929_4268_1_61 B K H a p))))) (@OAI.NumberTheory.ABC.Witt.Deg.mono_weight.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_4268_1_29 B K H a))) (ZMod p) (ec73929_4268_1_55 p ec_h0) (ec73929_4268_1_48 B (ec73929_4268_1_99 B K H a p)) (@HSMul.hSMul.{0, 0, 0} Real (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_4268_1_29 B K H a)) → Real) (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_4268_1_29 B K H a)) → Real) (@instHSMul.{0, 0} Real (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_4268_1_29 B K H a)) → Real) (@Function.hasSMul.{0, 0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_4268_1_29 B K H a))) Real Real (@instSMulOfMul.{0} Real Real.instMul))) B (ec73929_4268_1_81 B K H a p)) (ec73929_4268_1_100 B K H a p) f (@OAI.NumberTheory.ABC.Witt.Deg.scaled.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_4268_1_29 B K H a))) (ZMod p) (ec73929_4268_1_55 p ec_h0) (ec73929_4268_1_99 B K H a p) (ec73929_4268_1_81 B K H a p) f hf B (@LT.lt.le.{0} Real Real.instPreorder (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) B (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale.Bpos B K H g))) fun (i : Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_4268_1_29 B K H a))) ↦ @mul_le_mul_of_nonneg_right.{0} Real Real.instMul Real.instZero Real.instPreorder (ec73929_4268_1_81 B K H a p i) (ec73929_4268_1_24 B K H a (ec73929_4268_1_505 B K H a i)) B (@IsOrderedRing.toMulPosMono.{0} Real Real.semiring Real.partialOrder Real.instIsOrderedRing) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.size_le B K H a g (ec73929_4268_1_505 B K H a i)) (@OAI.NumberTheory.ABC.Witt.wt_nonneg.{0} (ec73929_4268_1_504 B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p i))))) (ec73929_4268_1_503 B K H g)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma rough : DegreeEnergyBounds (goalHigh / 2) (B ^ 3 / 2) (a.pull f) := by
  exact (by rename_i ec_h0; exact (ec73929_4268_1_506 B K H a p ec_h0 g f hf (@le_rfl Real Real.instPreorder (ec73929_4268_1_200 B))))

end

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_359 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73929_4902_1_353

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_361 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73929_4902_1_353

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_364 :
    Nat :=
  ec73929_4902_1_361 (nat_lit 1)

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_370 :
    Nat :=
  ec73929_4902_1_359 (nat_lit 1)

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_377 :
    Nat :=
  ec73929_4902_1_361 ec73929_4902_1_27

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_380 :
    Nat :=
  Nat.mul (nat_lit 70) ec73929_4902_1_370

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_385 :
    Nat :=
  ec73929_4902_1_359 ec73929_4902_1_27

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_386 :
    Nat :=
  Nat.mul (nat_lit 10000000000) ec73929_4902_1_364

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_388 :
    Nat :=
  Nat.add (nat_lit 0) ec73929_4902_1_370

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_390 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec73929_4902_1_370

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_396 :
    Nat :=
  ec73929_4902_1_361 ec73929_4902_1_74

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_400 :
    Nat :=
  Nat.mul (nat_lit 3) ec73929_4902_1_385

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_404 :
    Nat :=
  Nat.mul (nat_lit 65536) ec73929_4902_1_377

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_406 :
    Nat :=
  ec73929_4902_1_359 ec73929_4902_1_74

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_409 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 4095749973212159)) ec73929_4902_1_388

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_417 :
    Nat :=
  ec73929_4902_1_361 ec73929_4902_1_132

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_419 :
    Nat :=
  Nat.mul (nat_lit 2) ec73929_4902_1_406

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_421 :
    Nat :=
  Nat.mul (nat_lit 100) ec73929_4902_1_396

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_422 :
    Nat :=
  ec73929_4902_1_359 ec73929_4902_1_132

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_436 :
    Nat :=
  ec73929_4902_1_361 ec73929_4902_1_169

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_445 :
    Nat :=
  ec73929_4902_1_359 ec73929_4902_1_169

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_454 :
    Nat :=
  ec73929_4902_1_361 ec73929_4902_1_206

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_457 :
    Nat :=
  ec73929_4902_1_359 ec73929_4902_1_206

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_475 :
    Nat :=
  ec73929_4902_1_359 ec73929_4902_1_276

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_477 :
    Nat :=
  ec73929_4902_1_361 ec73929_4902_1_276

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_487 :
    Nat :=
  ec73929_4902_1_359 ec73929_4902_1_296

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_499 :
    Nat :=
  ec73929_4902_1_361 ec73929_4902_1_325

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_500 :
    Nat :=
  ec73929_4902_1_359 ec73929_4902_1_325

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_513 :
    Nat :=
  ec73929_4902_1_359 ec73929_4902_1_340

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_516 :
    Nat :=
  ec73929_4902_1_361 ec73929_4902_1_340

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_586 :
    Nat :=
  Nat.add ec73929_4902_1_421 ec73929_4902_1_380

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_587 :
    Nat :=
  Nat.add ec73929_4902_1_386 ec73929_4902_1_422

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_612 :
    Nat :=
  Nat.add ec73929_4902_1_445 ec73929_4902_1_390

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_618 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 8191)) ec73929_4902_1_586

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_622 :
    Nat :=
  ec73929_4902_1_8 ec73929_4902_1_587

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_635 :
    Nat :=
  Nat.add ec73929_4902_1_417 ec73929_4902_1_445

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_636 :
    Nat :=
  Nat.add ec73929_4902_1_454 ec73929_4902_1_400

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_638 :
    Nat :=
  ec73929_4902_1_8 ec73929_4902_1_635

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_640 :
    Nat :=
  ec73929_4902_1_37 ec73929_4902_1_636

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_644 :
    Nat :=
  Nat.add ec73929_4902_1_436 ec73929_4902_1_475

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_645 :
    Nat :=
  Nat.add ec73929_4902_1_385 ec73929_4902_1_513

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_658 :
    Nat :=
  ec73929_4902_1_37 ec73929_4902_1_644

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_659 :
    Nat :=
  ec73929_4902_1_37 ec73929_4902_1_645

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_681 :
    Nat :=
  Nat.add ec73929_4902_1_477 ec73929_4902_1_500

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_687 :
    Nat :=
  ec73929_4902_1_37 ec73929_4902_1_681

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_696 :
    Nat :=
  Nat.add ec73929_4902_1_499 ec73929_4902_1_516

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_707 :
    Nat :=
  Nat.add ec73929_4902_1_404 ec73929_4902_1_612

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_712 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 24)) ec73929_4902_1_707

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_765 :
    Nat :=
  Nat.add ec73929_4902_1_476 ec73929_4902_1_689

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_770 :
    Nat :=
  Nat.add ec73929_4902_1_712 ec73929_4902_1_409

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_772 :
    Nat :=
  ec73929_4902_1_13 ec73929_4902_1_765

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_776 :
    Nat :=
  Nat.add ec73929_4902_1_696 ec73929_4902_1_487

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_779 :
    Nat :=
  ec73929_4902_1_37 ec73929_4902_1_776

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_783 :
    Nat :=
  Nat.add ec73929_4902_1_638 ec73929_4902_1_622

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_798 :
    Nat :=
  Nat.add ec73929_4902_1_658 ec73929_4902_1_659

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_820 :
    Nat :=
  Nat.add ec73929_4902_1_618 ec73929_4902_1_783

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_828 :
    Nat :=
  Nat.add ec73929_4902_1_687 ec73929_4902_1_779

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_842 :
    Nat :=
  Nat.add ec73929_4902_1_772 ec73929_4902_1_756

omit g [Fact p.Prime] in
theorem ec73929_4902_1_854 :
    ∀ (B K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16383000021299100) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16383000021299100) ec73929_4902_1_353 (ec73929_4902_1_844 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16383000021299100) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16383000021299100) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16383000021299100) ec73929_4902_1_353 (ec73929_4902_1_844 B K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73929_4902_1_353 d) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 16383000021299100) ec73929_4902_1_353 (ec73929_4902_1_844 B K)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_857 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16383000021299100) ec73929_4902_1_353 (ec73929_4902_1_844 B K) ec73929_4902_1_353 (ec73929_4902_1_844 B K) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 16383000021299100) ec73929_4902_1_353 (ec73929_4902_1_844 B K)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_858 :
    ∀ (B K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16383000021299100) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16383000021299100) ec73929_4902_1_353 (ec73929_4902_1_844 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16383000021299100) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16383000021299100) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16383000021299100) ec73929_4902_1_353 (ec73929_4902_1_844 B K) d t :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 16383000021299100) ec73929_4902_1_353 (ec73929_4902_1_844 B K)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_859 :
    ∀ (B K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16383000021299100) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16383000021299100) ec73929_4902_1_353 (ec73929_4902_1_844 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16383000021299100) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16383000021299100) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16383000021299100) ec73929_4902_1_353 (ec73929_4902_1_844 B K)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73929_4902_1_353 d) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 16383000021299100) ec73929_4902_1_353 (ec73929_4902_1_844 B K)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_860 :
    ∀ (B K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73929_4902_1_856 B K) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73929_4902_1_856 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec73929_4902_1_856 B K)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_861 :
    ∀ (B K x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73929_4902_1_856 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73929_4902_1_856 B K) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_856 B K) (Nat.add k l) Bool.false :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec73929_4902_1_856 B K)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_862 :
    ∀ (B K x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73929_4902_1_856 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73929_4902_1_856 B K) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_856 B K) (Nat.add k l) Bool.false :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec73929_4902_1_856 B K)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_863 :
    ∀ (B K x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73929_4902_1_856 B K) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73929_4902_1_856 B K) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73929_4902_1_856 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec73929_4902_1_856 B K)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_864 :
    ∀ (B K : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_856 B K) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_856 B K) (Nat.mul (Nat.succ n) k) s :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec73929_4902_1_856 B K)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_865 :
    ∀ (B K x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73929_4902_1_856 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73929_4902_1_856 B K) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_856 B K) (Nat.add k l) Bool.true :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec73929_4902_1_856 B K)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_866 :
    ∀ (B K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73929_4902_1_856 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73929_4902_1_856 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec73929_4902_1_856 B K)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_867 :
    ∀ (B K : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_856 B K) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_856 B K) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_856 B K) (Nat.add k l) (Bool.or s t) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec73929_4902_1_856 B K)

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_870 :
    Nat :=
  Nat.add ec73929_4902_1_640 ec73929_4902_1_828

omit g [Fact p.Prime] in
theorem ec73929_4902_1_875 :
    ∀ (B K : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73929_4902_1_856 B K) ec73929_4902_1_107 ec73929_4902_1_370 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73929_4902_1_856 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec73929_4902_1_107) (Nat.mul n ec73929_4902_1_370) :=
  fun (B K : Real) ↦ ec73929_4902_1_860 B K ec73929_4902_1_107 ec73929_4902_1_370

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_877 :
    Nat :=
  Nat.add ec73929_4902_1_770 ec73929_4902_1_820

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_900 :
    Nat :=
  Nat.add ec73929_4902_1_819 ec73929_4902_1_829

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_906 :
    Nat :=
  Nat.add ec73929_4902_1_798 ec73929_4902_1_870

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_926 :
    Nat :=
  Nat.add ec73929_4902_1_842 ec73929_4902_1_900

omit g [Fact p.Prime] in
theorem ec73929_4902_1_931 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16383000021299100) ec73929_4902_1_353 (ec73929_4902_1_844 B K) ec73929_4902_1_340 (ec73929_4902_1_836 B K) :=
  fun (B K : Real) ↦ ec73929_4902_1_858 B K ec73929_4902_1_340 (ec73929_4902_1_115 B) (ec73929_4902_1_836 B K) (ec73929_4902_1_857 B K)

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_933 :
    Nat :=
  Nat.add ec73929_4902_1_889 ec73929_4902_1_922

omit g [Fact p.Prime] in
theorem ec73929_4902_1_935 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16383000021299100) ec73929_4902_1_353 (ec73929_4902_1_844 B K) ec73929_4902_1_325 (ec73929_4902_1_821 B K) :=
  fun (B K : Real) ↦ ec73929_4902_1_858 B K ec73929_4902_1_325 (ec73929_4902_1_47 K) (ec73929_4902_1_821 B K) (ec73929_4902_1_931 B K)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_944 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16383000021299100) ec73929_4902_1_353 (ec73929_4902_1_844 B K) ec73929_4902_1_296 (ec73929_4902_1_808 B) :=
  fun (B K : Real) ↦ ec73929_4902_1_858 B K ec73929_4902_1_296 (ec73929_4902_1_290 B K) (ec73929_4902_1_808 B) (ec73929_4902_1_935 B K)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_948 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16383000021299100) ec73929_4902_1_353 (ec73929_4902_1_844 B K) ec73929_4902_1_276 (ec73929_4902_1_791 B) :=
  fun (B K : Real) ↦ ec73929_4902_1_858 B K ec73929_4902_1_276 (ec73929_4902_1_64 B) (ec73929_4902_1_791 B) (ec73929_4902_1_944 B K)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_951 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16383000021299100) ec73929_4902_1_353 (ec73929_4902_1_844 B K) ec73929_4902_1_206 (ec73929_4902_1_755 B) :=
  fun (B K : Real) ↦ ec73929_4902_1_858 B K ec73929_4902_1_206 (ec73929_4902_1_345 B) (ec73929_4902_1_755 B) (ec73929_4902_1_948 B K)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_952 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16383000021299100) ec73929_4902_1_353 (ec73929_4902_1_844 B K)) B (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73929_4902_1_353 ec73929_4902_1_169) :=
  fun (B K : Real) ↦ ec73929_4902_1_859 B K ec73929_4902_1_169 B (ec73929_4902_1_723 B) (ec73929_4902_1_951 B K)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_953 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16383000021299100) ec73929_4902_1_353 (ec73929_4902_1_844 B K) ec73929_4902_1_169 (ec73929_4902_1_723 B) :=
  fun (B K : Real) ↦ ec73929_4902_1_858 B K ec73929_4902_1_169 B (ec73929_4902_1_723 B) (ec73929_4902_1_951 B K)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_956 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16383000021299100) ec73929_4902_1_353 (ec73929_4902_1_844 B K) ec73929_4902_1_132 (ec73929_4902_1_549 B) :=
  fun (B K : Real) ↦ ec73929_4902_1_858 B K ec73929_4902_1_132 ec73929_4902_1_478 (ec73929_4902_1_549 B) (ec73929_4902_1_953 B K)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_957 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16383000021299100) ec73929_4902_1_353 (ec73929_4902_1_844 B K) ec73929_4902_1_74 (ec73929_4902_1_336 B) :=
  fun (B K : Real) ↦ ec73929_4902_1_858 B K ec73929_4902_1_74 ec73929_4902_1_352 (ec73929_4902_1_336 B) (ec73929_4902_1_956 B K)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_961 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16383000021299100) ec73929_4902_1_353 (ec73929_4902_1_844 B K)) (ec73929_4902_1_9 B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73929_4902_1_353 ec73929_4902_1_27) :=
  fun (B K : Real) ↦ ec73929_4902_1_859 B K ec73929_4902_1_27 (ec73929_4902_1_9 B) ec73929_4902_1_202 (ec73929_4902_1_957 B K)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_962 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16383000021299100) ec73929_4902_1_353 (ec73929_4902_1_844 B K) ec73929_4902_1_27 ec73929_4902_1_202 :=
  fun (B K : Real) ↦ ec73929_4902_1_858 B K ec73929_4902_1_27 (ec73929_4902_1_9 B) ec73929_4902_1_202 (ec73929_4902_1_957 B K)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_963 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16383000021299100) ec73929_4902_1_353 (ec73929_4902_1_844 B K)) ec73929_4902_1_107 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73929_4902_1_353 (nat_lit 1)) :=
  fun (B K : Real) ↦ ec73929_4902_1_859 B K (nat_lit 1) ec73929_4902_1_107 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16383000021299100)) (ec73929_4902_1_962 B K)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_998 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_856 B K) (Nat.add ec73929_4902_1_687 ec73929_4902_1_779) (Bool.or Bool.false Bool.false) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec73929_4902_1_867 B K ec73929_4902_1_687 ec73929_4902_1_779 Bool.false Bool.false (ec73929_4902_1_864 B K ec73929_4902_1_681 Bool.false (nat_lit 409599) (ec73929_4902_1_862 B K (ec73929_4902_1_64 B) (ec73929_4902_1_47 K) ec73929_4902_1_477 ec73929_4902_1_500 (ec73929_4902_1_854 B K ec73929_4902_1_276 (ec73929_4902_1_64 B) (ec73929_4902_1_791 B) (ec73929_4902_1_944 B K)) (ec73929_4902_1_859 B K ec73929_4902_1_325 (ec73929_4902_1_47 K) (ec73929_4902_1_821 B K) (ec73929_4902_1_931 B K)) (ec73929_4902_1_256 B K H g))) (ec73929_4902_1_864 B K ec73929_4902_1_776 Bool.false (nat_lit 409599) (ec73929_4902_1_861 B K (ec73929_4902_1_201 B K) (ec73929_4902_1_290 B K) ec73929_4902_1_696 ec73929_4902_1_487 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec73929_4902_1_856 B K) (ec73929_4902_1_47 K) (ec73929_4902_1_115 B) ec73929_4902_1_499 ec73929_4902_1_516 (ec73929_4902_1_854 B K ec73929_4902_1_325 (ec73929_4902_1_47 K) (ec73929_4902_1_821 B K) (ec73929_4902_1_931 B K)) (ec73929_4902_1_854 B K ec73929_4902_1_340 (ec73929_4902_1_115 B) (ec73929_4902_1_836 B K) (ec73929_4902_1_857 B K))) (ec73929_4902_1_859 B K ec73929_4902_1_296 (ec73929_4902_1_290 B K) (ec73929_4902_1_808 B) (ec73929_4902_1_935 B K)) (ec73929_4902_1_943 B K H g)))

omit g [Fact p.Prime] in
theorem ec73929_4902_1_1006 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_856 B K) (Nat.add ec73929_4902_1_658 ec73929_4902_1_659) (Bool.or Bool.false Bool.false) :=
  fun (B K : Real) ↦ ec73929_4902_1_867 B K ec73929_4902_1_658 ec73929_4902_1_659 Bool.false Bool.false (ec73929_4902_1_864 B K ec73929_4902_1_644 Bool.false (nat_lit 409599) (ec73929_4902_1_861 B K B (ec73929_4902_1_64 B) ec73929_4902_1_436 ec73929_4902_1_475 (ec73929_4902_1_854 B K ec73929_4902_1_169 B (ec73929_4902_1_723 B) (ec73929_4902_1_951 B K)) (ec73929_4902_1_859 B K ec73929_4902_1_276 (ec73929_4902_1_64 B) (ec73929_4902_1_791 B) (ec73929_4902_1_944 B K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false B).2)) (ec73929_4902_1_864 B K ec73929_4902_1_645 Bool.false (nat_lit 409599) (ec73929_4902_1_861 B K (ec73929_4902_1_66 B) (ec73929_4902_1_115 B) ec73929_4902_1_385 ec73929_4902_1_513 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec73929_4902_1_856 B K) (ec73929_4902_1_9 B) ec73929_4902_1_385 (ec73929_4902_1_961 B K)) (ec73929_4902_1_859 B K ec73929_4902_1_340 (ec73929_4902_1_115 B) (ec73929_4902_1_836 B K) (ec73929_4902_1_857 B K)) (ec73929_4902_1_56 B)))

omit g [Fact p.Prime] in
theorem ec73929_4902_1_1013 :
    ∀ (B K : Real), @LT.lt.{0} Real Real.instLT (ec73929_4902_1_96 B) (ec73929_4902_1_200 B) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_856 B K) (Nat.add ec73929_4902_1_404 ec73929_4902_1_612) Bool.true :=
  fun (B K : Real) ↦ ec73929_4902_1_865 B K (ec73929_4902_1_96 B) (ec73929_4902_1_200 B) ec73929_4902_1_404 ec73929_4902_1_612 (ec73929_4902_1_866 B K (ec73929_4902_1_9 B) ec73929_4902_1_377 (nat_lit 65536) (ec73929_4902_1_854 B K ec73929_4902_1_27 (ec73929_4902_1_9 B) ec73929_4902_1_202 (ec73929_4902_1_957 B K))) (ec73929_4902_1_863 B K B ec73929_4902_1_146 ec73929_4902_1_445 ec73929_4902_1_390 (ec73929_4902_1_952 B K) (ec73929_4902_1_875 B K (nat_lit 1048576) (ec73929_4902_1_963 B K)))

omit g [Fact p.Prime] in
theorem ec73929_4902_1_1015 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_856 B K) ec73929_4902_1_870 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_856 B K) (Nat.add ec73929_4902_1_798 ec73929_4902_1_870) (Bool.or Bool.false Bool.false) :=
  fun (B K : Real) ↦ ec73929_4902_1_867 B K ec73929_4902_1_798 ec73929_4902_1_870 Bool.false Bool.false (ec73929_4902_1_1006 B K)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_1038 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_856 B K) (Nat.add ec73929_4902_1_404 ec73929_4902_1_612) Bool.true :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec73929_4902_1_1013 B K (ec73929_4902_1_940 B K H g)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_1045 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_856 B K) (Nat.mul (Nat.succ (nat_lit 24)) ec73929_4902_1_707) Bool.true :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec73929_4902_1_864 B K ec73929_4902_1_707 Bool.true (nat_lit 24) (ec73929_4902_1_1038 B K H g)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_1050 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_856 B K) ec73929_4902_1_409 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_856 B K) (Nat.add ec73929_4902_1_712 ec73929_4902_1_409) (Bool.or Bool.true Bool.true) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec73929_4902_1_867 B K ec73929_4902_1_712 ec73929_4902_1_409 Bool.true Bool.true (ec73929_4902_1_1045 B K H g)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_1059 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_856 B K) (Nat.add ec73929_4902_1_638 ec73929_4902_1_622) (Bool.or Bool.false Bool.false) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec73929_4902_1_867 B K ec73929_4902_1_638 ec73929_4902_1_622 Bool.false Bool.false (ec73929_4902_1_864 B K ec73929_4902_1_635 Bool.false (nat_lit 409574) (ec73929_4902_1_862 B K ec73929_4902_1_478 B ec73929_4902_1_417 ec73929_4902_1_445 (ec73929_4902_1_854 B K ec73929_4902_1_132 ec73929_4902_1_478 (ec73929_4902_1_549 B) (ec73929_4902_1_953 B K)) (ec73929_4902_1_952 B K) (ec73929_4902_1_78 B K H g))) (ec73929_4902_1_864 B K ec73929_4902_1_587 Bool.false (nat_lit 409574) (ec73929_4902_1_861 B K ec73929_4902_1_160 ec73929_4902_1_478 ec73929_4902_1_386 ec73929_4902_1_422 (ec73929_4902_1_866 B K ec73929_4902_1_107 ec73929_4902_1_364 (nat_lit 10000000000) (ec73929_4902_1_854 B K (nat_lit 1) ec73929_4902_1_107 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16383000021299100)) (ec73929_4902_1_962 B K))) (ec73929_4902_1_859 B K ec73929_4902_1_132 ec73929_4902_1_478 (ec73929_4902_1_549 B) (ec73929_4902_1_953 B K)) ec73929_4902_1_680))

omit g [Fact p.Prime] in
theorem ec73929_4902_1_1074 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_856 B K) (Nat.add ec73929_4902_1_640 ec73929_4902_1_828) (Bool.or Bool.false Bool.false) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec73929_4902_1_867 B K ec73929_4902_1_640 ec73929_4902_1_828 Bool.false Bool.false (ec73929_4902_1_864 B K ec73929_4902_1_636 Bool.false (nat_lit 409599) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec73929_4902_1_856 B K) (ec73929_4902_1_345 B) (ec73929_4902_1_94 B) ec73929_4902_1_454 ec73929_4902_1_400 (ec73929_4902_1_854 B K ec73929_4902_1_206 (ec73929_4902_1_345 B) (ec73929_4902_1_755 B) (ec73929_4902_1_948 B K)) (ec73929_4902_1_860 B K (ec73929_4902_1_9 B) ec73929_4902_1_385 (nat_lit 3) (ec73929_4902_1_961 B K)) (ec73929_4902_1_253 B))) (ec73929_4902_1_998 B K H g)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_1077 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_856 B K) (Nat.add ec73929_4902_1_712 ec73929_4902_1_409) (Bool.or Bool.true Bool.true) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec73929_4902_1_1050 B K H g (ec73929_4902_1_864 B K ec73929_4902_1_388 Bool.true (nat_lit 4095749973212159) (ec73929_4902_1_865 B K OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec73929_4902_1_107 (nat_lit 0) ec73929_4902_1_370 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec73929_4902_1_856 B K)) (ec73929_4902_1_963 B K) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

omit g [Fact p.Prime] in
theorem ec73929_4902_1_1084 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_856 B K) ec73929_4902_1_820 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_856 B K) (Nat.add ec73929_4902_1_770 ec73929_4902_1_820) (Bool.or Bool.true Bool.true) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec73929_4902_1_867 B K ec73929_4902_1_770 ec73929_4902_1_820 Bool.true Bool.true (ec73929_4902_1_1077 B K H g)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_1103 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_856 B K) (Nat.add ec73929_4902_1_618 ec73929_4902_1_783) (Bool.or Bool.true Bool.false) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec73929_4902_1_867 B K ec73929_4902_1_618 ec73929_4902_1_783 Bool.true Bool.false (ec73929_4902_1_864 B K ec73929_4902_1_586 Bool.true (nat_lit 8191) (ec73929_4902_1_865 B K ec73929_4902_1_366 ec73929_4902_1_154 ec73929_4902_1_421 ec73929_4902_1_380 (ec73929_4902_1_866 B K ec73929_4902_1_352 ec73929_4902_1_396 (nat_lit 100) (ec73929_4902_1_854 B K ec73929_4902_1_74 ec73929_4902_1_352 (ec73929_4902_1_336 B) (ec73929_4902_1_956 B K))) (ec73929_4902_1_875 B K (nat_lit 70) (ec73929_4902_1_963 B K)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2)) (ec73929_4902_1_1059 B K H g)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_1110 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_722 B) (Nat.add ec73929_4902_1_570 ec73929_4902_1_568) (Bool.or Bool.true Bool.true) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec73929_4902_1_728 B ec73929_4902_1_570 ec73929_4902_1_568 Bool.true Bool.true (ec73929_4902_1_728 B ec73929_4902_1_331 ec73929_4902_1_464 Bool.false Bool.true (ec73929_4902_1_731 B ec73929_4902_1_303 Bool.false (nat_lit 2559) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec73929_4902_1_722 B) ec73929_4902_1_140 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec73929_4902_1_260 (nat_lit 0) (ec73929_4902_1_720 B ec73929_4902_1_29 ec73929_4902_1_140 ec73929_4902_1_216 (ec73929_4902_1_904 B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec73929_4902_1_722 B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec73929_4902_1_140 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false)))) (ec73929_4902_1_731 B ec73929_4902_1_443 Bool.true (nat_lit 16383) (ec73929_4902_1_730 B ec73929_4902_1_363 ec73929_4902_1_142 ec73929_4902_1_319 ec73929_4902_1_285 (ec73929_4902_1_726 B ec73929_4902_1_352 ec73929_4902_1_310 (nat_lit 10) (ec73929_4902_1_720 B ec73929_4902_1_75 ec73929_4902_1_352 ec73929_4902_1_373 (ec73929_4902_1_868 B))) (ec73929_4902_1_725 B ec73929_4902_1_107 ec73929_4902_1_238 (nat_lit 7) (ec73929_4902_1_928 B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 680) ec73929_4902_1_80 ec73929_4902_1_483 (Nat.add ec73929_4902_1_212 ec73929_4902_1_180) ec73929_4902_1_363 ec73929_4902_1_142 (Nat.mul (nat_lit 10) ec73929_4902_1_188) (Nat.mul (nat_lit 7) ec73929_4902_1_131) (ec73929_4902_1_542 ec73929_4902_1_352 ec73929_4902_1_188 (nat_lit 10) (ec73929_4902_1_532 ec73929_4902_1_50 ec73929_4902_1_352 ec73929_4902_1_227 ec73929_4902_1_530)) (ec73929_4902_1_538 ec73929_4902_1_107 ec73929_4902_1_131 (nat_lit 7) (ec73929_4902_1_534 (nat_lit 1) ec73929_4902_1_107 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec73929_4902_1_781)) (nat_lit 9) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec73929_4902_1_531 ec73929_4902_1_366 ec73929_4902_1_154 ec73929_4902_1_212 ec73929_4902_1_180 (ec73929_4902_1_538 ec73929_4902_1_352 ec73929_4902_1_168 (nat_lit 100) (ec73929_4902_1_534 ec73929_4902_1_50 ec73929_4902_1_352 ec73929_4902_1_227 ec73929_4902_1_530)) (ec73929_4902_1_542 ec73929_4902_1_107 ec73929_4902_1_122 (nat_lit 70) (ec73929_4902_1_532 (nat_lit 1) ec73929_4902_1_107 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec73929_4902_1_781)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2))))) (ec73929_4902_1_1100 B K H g)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_1113 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → @LT.lt.{0} Real Real.instLT ec73929_4902_1_447 (ec73929_4902_1_345 B) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 1379640) ec73929_4902_1_182 (ec73929_4902_1_697 B) (Nat.add ec73929_4902_1_570 ec73929_4902_1_568) ec73929_4902_1_447 (ec73929_4902_1_345 B) (Nat.add ec73929_4902_1_268 ec73929_4902_1_317) (ec73929_4902_1_197 ec73929_4902_1_125) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec73929_4902_1_722 B) ec73929_4902_1_140 ec73929_4902_1_367 ec73929_4902_1_268 ec73929_4902_1_317 (ec73929_4902_1_721 B ec73929_4902_1_29 ec73929_4902_1_140 ec73929_4902_1_216 (ec73929_4902_1_904 B)) (ec73929_4902_1_725 B ec73929_4902_1_352 ec73929_4902_1_294 (nat_lit 64) (ec73929_4902_1_721 B ec73929_4902_1_75 ec73929_4902_1_352 ec73929_4902_1_373 (ec73929_4902_1_868 B)))) (ec73929_4902_1_720 B ec73929_4902_1_125 (ec73929_4902_1_345 B) ec73929_4902_1_563 (ec73929_4902_1_719 B)) (nat_lit 2559) (@Eq.refl.{1} Bool Bool.true) (ec73929_4902_1_1110 B K H g)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_1118 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_856 B K) (Nat.add ec73929_4902_1_798 ec73929_4902_1_870) (Bool.or Bool.false Bool.false) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec73929_4902_1_1015 B K (ec73929_4902_1_1074 B K H g)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_1119 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec73929_4902_1_329 B) ec73929_4902_1_143 → False :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec73929_4902_1_329 B) ec73929_4902_1_143) (ec73929_4902_1_345 B) ec73929_4902_1_447 (ec73929_4902_1_90 (nat_lit 64) (ec73929_4902_1_329 B) ec73929_4902_1_107 (ec73929_4902_1_941 B K H g)) (ec73929_4902_1_1113 B K H g)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_1120 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → @LT.lt.{0} Real Real.instLT ec73929_4902_1_143 (ec73929_4902_1_329 B) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec73929_4902_1_329 B) ec73929_4902_1_143 (ec73929_4902_1_1119 B K H g)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_1128 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_891 B K) (Nat.add ec73929_4902_1_442 ec73929_4902_1_460) Bool.true :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec73929_4902_1_1031 B K (ec73929_4902_1_1120 B K H g)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_1129 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_856 B K) (Nat.add ec73929_4902_1_770 ec73929_4902_1_820) (Bool.or Bool.true Bool.true) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec73929_4902_1_1084 B K H g (ec73929_4902_1_1103 B K H g)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_1130 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_891 B K) (Nat.mul (Nat.succ (nat_lit 524263)) ec73929_4902_1_642) Bool.true :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec73929_4902_1_896 B K ec73929_4902_1_642 Bool.true (nat_lit 524263) (ec73929_4902_1_1128 B K H g)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_1131 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_891 B K) ec73929_4902_1_682 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_891 B K) (Nat.add ec73929_4902_1_648 ec73929_4902_1_682) (Bool.or Bool.true Bool.true) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec73929_4902_1_901 B K ec73929_4902_1_648 ec73929_4902_1_682 Bool.true Bool.true (ec73929_4902_1_1130 B K H g)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_1132 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_856 B K) ec73929_4902_1_906 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_856 B K) (Nat.add ec73929_4902_1_877 ec73929_4902_1_906) (Bool.or Bool.true Bool.false) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec73929_4902_1_867 B K ec73929_4902_1_877 ec73929_4902_1_906 Bool.true Bool.false (ec73929_4902_1_1129 B K H g)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_1141 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_856 B K) (Nat.add ec73929_4902_1_877 ec73929_4902_1_906) (Bool.or Bool.true Bool.false) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec73929_4902_1_1132 B K H g (ec73929_4902_1_1118 B K H g)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_1143 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → @LT.lt.{0} Real Real.instLT (ec73929_4902_1_533 B) (ec73929_4902_1_290 B K) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 16383000021299100) ec73929_4902_1_353 (ec73929_4902_1_844 B K) (Nat.add ec73929_4902_1_877 ec73929_4902_1_906) (ec73929_4902_1_533 B) (ec73929_4902_1_290 B K) (Nat.add ec73929_4902_1_457 ec73929_4902_1_419) (ec73929_4902_1_361 ec73929_4902_1_296) (ec73929_4902_1_863 B K (ec73929_4902_1_345 B) ec73929_4902_1_365 ec73929_4902_1_457 ec73929_4902_1_419 (ec73929_4902_1_859 B K ec73929_4902_1_206 (ec73929_4902_1_345 B) (ec73929_4902_1_755 B) (ec73929_4902_1_948 B K)) (ec73929_4902_1_860 B K ec73929_4902_1_352 ec73929_4902_1_406 (nat_lit 2) (ec73929_4902_1_859 B K ec73929_4902_1_74 ec73929_4902_1_352 (ec73929_4902_1_336 B) (ec73929_4902_1_956 B K)))) (ec73929_4902_1_854 B K ec73929_4902_1_296 (ec73929_4902_1_290 B K) (ec73929_4902_1_808 B) (ec73929_4902_1_935 B K)) (nat_lit 409599) (@Eq.refl.{1} Bool Bool.true) (ec73929_4902_1_1141 B K H g)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_1144 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec73929_4902_1_242 B K) (ec73929_4902_1_344 B) → False :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec73929_4902_1_242 B K) (ec73929_4902_1_344 B)) (ec73929_4902_1_290 B K) (ec73929_4902_1_533 B) (ec73929_4902_1_330 B K (ec73929_4902_1_329 B) (ec73929_4902_1_942 B K H g)) (ec73929_4902_1_1143 B K H g)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_1145 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → @LT.lt.{0} Real Real.instLT (ec73929_4902_1_344 B) (ec73929_4902_1_242 B K) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec73929_4902_1_242 B K) (ec73929_4902_1_344 B) (ec73929_4902_1_1144 B K H g)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_1146 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_891 B K) (Nat.add ec73929_4902_1_468 ec73929_4902_1_489) Bool.true :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec73929_4902_1_1004 B K (ec73929_4902_1_1145 B K H g)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_1147 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_891 B K) (Nat.mul (Nat.succ (nat_lit 196600)) ec73929_4902_1_670) Bool.true :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec73929_4902_1_896 B K ec73929_4902_1_670 Bool.true (nat_lit 196600) (ec73929_4902_1_1146 B K H g)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_1149 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_891 B K) (Nat.add ec73929_4902_1_648 ec73929_4902_1_682) (Bool.or Bool.true Bool.true) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec73929_4902_1_1131 B K H g (ec73929_4902_1_1147 B K H g)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_1150 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_891 B K) (Nat.add ec73929_4902_1_774 ec73929_4902_1_802) (Bool.or Bool.true Bool.true) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec73929_4902_1_1076 B K H g (ec73929_4902_1_1149 B K H g)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_1151 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_891 B K) (Nat.add ec73929_4902_1_886 ec73929_4902_1_869) (Bool.or Bool.false Bool.true) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec73929_4902_1_1125 B K H g (ec73929_4902_1_1150 B K H g)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_1152 :
    ∀ (B K : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_907 B K) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_907 B K) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_907 B K) (Nat.add k l) (Bool.or s t) :=
  fun (B K : Real) ↦ ec73929_4902_1_915 B K

omit g [Fact p.Prime] in
theorem ec73929_4902_1_1153 :
    ∀ (B K : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_891 B K) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_891 B K) (Nat.mul (Nat.succ n) k) s :=
  fun (B K : Real) ↦ ec73929_4902_1_896 B K

omit g [Fact p.Prime] in
theorem ec73929_4902_1_1155 :
    ∀ (B K : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_891 B K) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_891 B K) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_891 B K) (Nat.add k l) (Bool.or s t) :=
  fun (B K : Real) ↦ ec73929_4902_1_901 B K

omit g [Fact p.Prime] in
theorem ec73929_4902_1_1157 :
    ∀ (B K x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73929_4902_1_891 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73929_4902_1_891 B K) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4902_1_891 B K) (Nat.add k l) Bool.true :=
  fun (B K : Real) ↦ ec73929_4902_1_902 B K

omit g [Fact p.Prime] in
theorem ec73929_4902_1_1158 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → Not (@LE.le.{0} Real Real.instLE (ec73929_4902_1_637 B K) (ec73929_4902_1_210 B K)) → False :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (h : Not (@LE.le.{0} Real Real.instLE (ec73929_4902_1_637 B K) (ec73929_4902_1_210 B K))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 2122836) ec73929_4902_1_423 (ec73929_4902_1_905 B K) (Nat.add ec73929_4902_1_926 ec73929_4902_1_933) (ec73929_4902_1_1152 B K ec73929_4902_1_926 ec73929_4902_1_933 Bool.true Bool.false (ec73929_4902_1_1152 B K ec73929_4902_1_842 ec73929_4902_1_900 Bool.true Bool.false (ec73929_4902_1_1152 B K ec73929_4902_1_772 ec73929_4902_1_756 Bool.false Bool.true (ec73929_4902_1_919 B K ec73929_4902_1_765 Bool.false (nat_lit 3199) (ec73929_4902_1_1104 B K (ec73929_4902_1_330 B K (ec73929_4902_1_424 B K) (ec73929_4902_1_942 B K H g) (ec73929_4902_1_1043 B K (ec73929_4902_1_1155 B K ec73929_4902_1_924 ec73929_4902_1_927 Bool.true Bool.true (ec73929_4902_1_1155 B K ec73929_4902_1_839 ec73929_4902_1_873 Bool.true Bool.false (ec73929_4902_1_1094 B K H g (ec73929_4902_1_1155 B K ec73929_4902_1_465 ec73929_4902_1_694 Bool.true Bool.true (ec73929_4902_1_1153 B K ec73929_4902_1_446 Bool.true (nat_lit 9670963835059264360022015) (ec73929_4902_1_1157 B K OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec73929_4902_1_107 (nat_lit 0) ec73929_4902_1_420 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec73929_4902_1_891 B K)) (ec73929_4902_1_976 B K) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec73929_4902_1_1153 B K ec73929_4902_1_686 Bool.true (nat_lit 262139) (ec73929_4902_1_1157 B K (ec73929_4902_1_1154 B K) (ec73929_4902_1_1156 B K) ec73929_4902_1_491 ec73929_4902_1_501 (ec73929_4902_1_890 B K ec73929_4902_1_220 (ec73929_4902_1_1154 B K) (ec73929_4902_1_733 B K) (ec73929_4902_1_964 B K)) (ec73929_4902_1_894 B K ec73929_4902_1_271 (ec73929_4902_1_1156 B K) (ec73929_4902_1_777 B K) (ec73929_4902_1_959 B K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec73929_4902_1_1156 B K) (ec73929_4902_1_210 B K) h))))) (ec73929_4902_1_1127 B K)) (ec73929_4902_1_1151 B K H g)))))) (ec73929_4902_1_1121 B K)) (ec73929_4902_1_1134 B K)) (ec73929_4902_1_1148 B K H g)) (@Eq.refl.{1} Bool Bool.true)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_1159 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → @LE.le.{0} Real Real.instLE (ec73929_4902_1_637 B K) (ec73929_4902_1_210 B K) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ @Classical.byContradiction (@LE.le.{0} Real Real.instLE (ec73929_4902_1_637 B K) (ec73929_4902_1_210 B K)) (ec73929_4902_1_1158 B K H g)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_1160 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → @LE.le.{0} Real (@Preorder.toLE.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@AddCommMagma.toAdd.{0} Real (@AddCommSemigroup.toAddCommMagma.{0} Real (@AddCommMonoid.toAddCommSemigroup.{0} Real Real.instAddCommMonoid)))) (ec73929_4902_1_649 B K H a) (ec73929_4902_1_210 B K)) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@AddCommMagma.toAdd.{0} Real (@AddCommSemigroup.toAddCommMagma.{0} Real (@AddCommMonoid.toAddCommSemigroup.{0} Real Real.instAddCommMonoid)))) (ec73929_4902_1_567 B K H a) (ec73929_4902_1_637 B K)) → @LE.le.{0} Real (@Preorder.toLE.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) (ec73929_4902_1_649 B K H a) (ec73929_4902_1_567 B K H a) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ @Mathlib.Tactic.LinearCombination.le_of_le.{0} Real (ec73929_4902_1_637 B K) (ec73929_4902_1_649 B K H a) (ec73929_4902_1_210 B K) (ec73929_4902_1_567 B K H a) Real.instAddCommMonoid Real.partialOrder Real.instIsOrderedCancelAddMonoid (ec73929_4902_1_1159 B K H g)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma room :
    B ^ 3 + (K * (a.T - 1 / B) + B) ≤ goalLow := by
  exact (ec73929_4902_1_1160 B K H a g (ec73929_4902_1_1140 B K H a))

/-! ## Single correction -/

omit g [Fact p.Prime] in
theorem ec73929_5836_1_96 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ {f : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a) (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))}, @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0))) (@OAI.NumberTheory.ABC.Witt.wt.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) B (@Nat.cast.{0} Real Real.instNatCast (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.lastWeight p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a)))) f → @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a) p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) B (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) K) (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))) (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) B (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))) (@DFunLike.coe.{1, 1, 1} (@AlgHom.{0, 0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a) (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a) (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0))) (@AddMonoidAlgebra.semiring.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@Finsupp.instAddMonoid.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) Nat Nat.instAddMonoid)) (@AddMonoidAlgebra.semiring.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@Finsupp.instAddMonoid.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) Nat Nat.instAddMonoid)) (@AddMonoidAlgebra.algebra.{0, 0, 0} (ZMod p) (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0))) (@CommSemiring.toSemiring.{0} (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@Algebra.id.{0} (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@Finsupp.instAddMonoid.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) Nat Nat.instAddMonoid)) (@AddMonoidAlgebra.algebra.{0, 0, 0} (ZMod p) (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0))) (@CommSemiring.toSemiring.{0} (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@Algebra.id.{0} (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@Finsupp.instAddMonoid.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) Nat Nat.instAddMonoid))) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a) (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (fun (x : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a) (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) ↦ @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a) (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@AlgHom.funLike.{0, 0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a) (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a) (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0))) (@AddMonoidAlgebra.semiring.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@Finsupp.instAddMonoid.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) Nat Nat.instAddMonoid)) (@AddMonoidAlgebra.semiring.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@Finsupp.instAddMonoid.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) Nat Nat.instAddMonoid)) (@AddMonoidAlgebra.algebra.{0, 0, 0} (ZMod p) (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0))) (@CommSemiring.toSemiring.{0} (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@Algebra.id.{0} (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@Finsupp.instAddMonoid.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) Nat Nat.instAddMonoid)) (@AddMonoidAlgebra.algebra.{0, 0, 0} (ZMod p) (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0))) (@CommSemiring.toSemiring.{0} (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@Algebra.id.{0} (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@Finsupp.instAddMonoid.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) Nat Nat.instAddMonoid))) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.pull B K H a p ec_h0) f) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.rough B K H a p ec_h0 g

omit g [Fact p.Prime] in
theorem ec73929_5836_1_486 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → @LE.le.{0} Real (@Preorder.toLE.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) (ec73929_5836_1_321 B K H a) (ec73929_5836_1_257 B K H a) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ @Mathlib.Tactic.LinearCombination.le_of_le.{0} Real (ec73929_5836_1_339 B K H a) (ec73929_5836_1_321 B K H a) (ec73929_5836_1_297 B K H a) (ec73929_5836_1_257 B K H a) Real.instAddCommMonoid Real.partialOrder Real.instIsOrderedCancelAddMonoid (@add_le_add.{0} Real Real.instAdd Real.instPreorder (@IsOrderedAddMonoid.toAddLeftMono.{0} Real Real.instAddCommMonoid Real.instPreorder Real.instIsOrderedAddMonoid) (@IsOrderedAddMonoid.toAddRightMono.{0} Real Real.instAddCommMonoid Real.instPreorder Real.instIsOrderedAddMonoid) (ec73929_5836_1_229 B K H a) (ec73929_5836_1_129 B K H a) (ec73929_5836_1_287 B K H a) (ec73929_5836_1_257 B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.size_L B K H a g) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.room B K H a g)) (ec73929_5836_1_485 B K H a)

omit g [Fact p.Prime] in
theorem ec73929_5836_1_487 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → @LE.le.{0} Real Real.instLE (ec73929_5836_1_373 B K H a) (ec73929_5836_1_257 B K H a) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ @Eq.mpr.{0} (@LE.le.{0} Real Real.instLE (ec73929_5836_1_373 B K H a) (ec73929_5836_1_257 B K H a)) (@LE.le.{0} Real Real.instLE (ec73929_5836_1_321 B K H a) (ec73929_5836_1_257 B K H a)) (@id.{0} (@Eq.{1} Prop (@LE.le.{0} Real Real.instLE (ec73929_5836_1_373 B K H a) (ec73929_5836_1_257 B K H a)) (@LE.le.{0} Real Real.instLE (ec73929_5836_1_321 B K H a) (ec73929_5836_1_257 B K H a))) (@ec73929_5836_1_27 (ec73929_5836_1_366 B) (ec73929_5836_1_163 B) (fun (_a : Real) ↦ @LE.le.{0} Real Real.instLE (ec73929_5836_1_86 (ec73929_5836_1_142 B K H a _a) (ec73929_5836_1_262 B K H a)) (ec73929_5836_1_257 B K H a)) (ec73929_5836_1_240 B))) (ec73929_5836_1_486 B K H a g)

omit g [Fact p.Prime] in
theorem ec73929_5836_1_829 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (x₀ : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) (M Y Z : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a) (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0))) (@OAI.NumberTheory.ABC.Witt.wt.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) B (@Nat.cast.{0} Real Real.instNatCast (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.lastWeight p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a)))) Y → @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0))) (@OAI.NumberTheory.ABC.Witt.wt.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) B (@Nat.cast.{0} Real Real.instNatCast (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.lastWeight p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a)))) Z → @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0))) (@OAI.NumberTheory.ABC.Witt.scaledWt.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.size B K H a)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real Real.instSub) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.size B K H a (@Option.some.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.d B K H a))) (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) B)) (@Nat.cast.{0} Real Real.instNatCast (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.lastWeight p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a)))) Y → ∀ (r : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0)), (@Exists.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0)) fun (q : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0)) ↦ And (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_5836_1_66 B K H a) p (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) (ec73929_5836_1_338 B K H a) (ec73929_5836_1_246 B) r) (And (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_5836_1_66 B K H a) p (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) (ec73929_5836_1_260 B K) (ec73929_5836_1_246 B) q) (And (@Eq.{1} (ZMod p) (ec73929_5836_1_422 B K H a p ec_h0 x₀ r) (ec73929_5836_1_189 p ec_h0)) (@Eq.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0)) (ec73929_5836_1_430 B K H a p ec_h0 M) (ec73929_5836_1_396 B K H a p ec_h0 r (ec73929_5836_1_419 B K H a p ec_h0 q)))))) → @Exists.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_5836_1_543 B K H a) (ZMod p) (ec73929_5836_1_488 p ec_h0)) fun (c : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_5836_1_543 B K H a) (ZMod p) (ec73929_5836_1_488 p ec_h0)) ↦ @Exists.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_5836_1_545 B K H a) (ZMod p) (ec73929_5836_1_488 p ec_h0)) fun (d : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_5836_1_545 B K H a) (ZMod p) (ec73929_5836_1_488 p ec_h0)) ↦ And (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_5836_1_547 B K H a) p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_5836_1_498 B K H a) (ec73929_5836_1_163 B) c) (And (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_5836_1_547 B K H a) p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_5836_1_494 B K) (ec73929_5836_1_163 B) d) (And (@Eq.{1} (ZMod p) (ec73929_5836_1_527 B K H a p ec_h0 x₀ c) (ec73929_5836_1_490 p ec_h0)) (∀ (x : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int), @OAI.NumberTheory.ABC.Witt.Jet.{0, 0} p (ec73929_5836_1_547 B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ZMod p) (ZMod.commRing p) ec_h0 (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.center (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p (ec73929_5836_1_547 B K H a) ec_h0 (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.decode B K H a x)) (ec73929_5836_1_548 B K H a p) Y (ec73929_5836_1_530 B K H a p ec_h0 Z) → @OAI.NumberTheory.ABC.Witt.Jet.{0, 0} p (ec73929_5836_1_547 B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ZMod p) (ZMod.commRing p) ec_h0 (ec73929_5836_1_512 B K H a p ec_h0 x) (ec73929_5836_1_548 B K H a p) (ec73929_5836_1_537 B K H a p ec_h0 M Y c) (ec73929_5836_1_519 B K H a p ec_h0 d)))) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (x₀ : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) (M Y Z : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a) (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (hY : @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0))) (@OAI.NumberTheory.ABC.Witt.wt.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) B (@Nat.cast.{0} Real Real.instNatCast (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.lastWeight p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a)))) Y) (hZ : @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a))
    (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0))) (@OAI.NumberTheory.ABC.Witt.wt.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) B (@Nat.cast.{0} Real Real.instNatCast (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.lastWeight p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a)))) Z) (hy : @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0))) (@OAI.NumberTheory.ABC.Witt.scaledWt.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.size B K H a)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real Real.instSub) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.size B K H a (@Option.some.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)
    (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.d B K H a))) (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) B)) (@Nat.cast.{0} Real Real.instNatCast (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.lastWeight p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a)))) Y) (r : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0)) (h : @Exists.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0)) fun (q : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) (ec73929_5836_1_66 B K H a)
    (ZMod p) (ec73929_5836_1_103 p ec_h0)) ↦ And (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_5836_1_66 B K H a) p (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) (ec73929_5836_1_338 B K H a) (ec73929_5836_1_246 B) r) (And (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_5836_1_66 B K H a) p (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) (ec73929_5836_1_260 B K) (ec73929_5836_1_246 B) q) (And (@Eq.{1} (ZMod p) (ec73929_5836_1_422 B K H a p ec_h0 x₀ r) (ec73929_5836_1_189 p ec_h0)) (@Eq.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0)) (ec73929_5836_1_430 B K H a p ec_h0 M) (ec73929_5836_1_396 B K H a p ec_h0 r (ec73929_5836_1_419 B K H a p ec_h0 q)))))) ↦ @ec73929_5836_1_225 B K H a p ec_h0 (fun
    (q : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) (ec73929_5836_1_497 B K H a) (ZMod p) (ec73929_5836_1_488 p ec_h0)) ↦ And (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_5836_1_542 B K H a) p (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) (ec73929_5836_1_496 B K H a) (ec73929_5836_1_246 B) r) (And (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_5836_1_542 B K H a) p (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) (ec73929_5836_1_492 B K) (ec73929_5836_1_246 B) q) (And (@Eq.{1} (ZMod p) (ec73929_5836_1_535 B K H a p ec_h0 x₀ r) (ec73929_5836_1_490 p ec_h0)) (@Eq.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin
    (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) (ec73929_5836_1_542 B K H a) (ZMod p) (ec73929_5836_1_488 p ec_h0)) (ec73929_5836_1_531 B K H a p ec_h0 M) (ec73929_5836_1_528 B K H a p ec_h0 r (ec73929_5836_1_521 B K H a p ec_h0 q)))))) (fun (x : @Exists.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) (ec73929_5836_1_497 B K H a) (ZMod p) (ec73929_5836_1_488 p ec_h0)) fun (q : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) (ec73929_5836_1_497 B K H a) (ZMod p) (ec73929_5836_1_488 p ec_h0)) ↦ And (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_5836_1_497 B K H a) p (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) (ec73929_5836_1_496 B K H a) (ec73929_5836_1_246 B) r) (And (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds
    (ec73929_5836_1_497 B K H a) p (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) (ec73929_5836_1_492 B K) (ec73929_5836_1_246 B) q) (And (@Eq.{1} (ZMod p) (ec73929_5836_1_535 B K H a p ec_h0 x₀ r) (ec73929_5836_1_490 p ec_h0)) (@Eq.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) (ec73929_5836_1_497 B K H a) (ZMod p) (ec73929_5836_1_488 p ec_h0)) (ec73929_5836_1_531 B K H a p ec_h0 M) (ec73929_5836_1_528 B K H a p ec_h0 r (ec73929_5836_1_521 B K H a p ec_h0 q)))))) ↦ @Exists.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_5836_1_543 B K H a) (ZMod p) (ec73929_5836_1_488 p ec_h0)) fun (c : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_5836_1_543 B K H a) (ZMod p) (ec73929_5836_1_488 p ec_h0)) ↦ @Exists.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_5836_1_545 B K H a) (ZMod p) (ec73929_5836_1_488 p ec_h0)) fun
    (d : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_5836_1_545 B K H a) (ZMod p) (ec73929_5836_1_488 p ec_h0)) ↦ And (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_5836_1_547 B K H a) p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_5836_1_498 B K H a) (ec73929_5836_1_163 B) c) (And (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_5836_1_547 B K H a) p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_5836_1_494 B K) (ec73929_5836_1_163 B) d) (And (@Eq.{1} (ZMod p) (ec73929_5836_1_527 B K H a p ec_h0 x₀ c) (ec73929_5836_1_490 p ec_h0)) (∀ (x : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int), @OAI.NumberTheory.ABC.Witt.Jet.{0, 0} p (ec73929_5836_1_547 B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ZMod p) (ZMod.commRing p) ec_h0 (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.center (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p (ec73929_5836_1_547 B K H a) ec_h0 (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.decode B K H a x)) (ec73929_5836_1_548 B K H a p) Y (ec73929_5836_1_530 B K H a p ec_h0 Z) → @OAI.NumberTheory.ABC.Witt.Jet.{0, 0} p (ec73929_5836_1_547 B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ZMod p)
    (ZMod.commRing p) ec_h0 (ec73929_5836_1_512 B K H a p ec_h0 x) (ec73929_5836_1_548 B K H a p) (ec73929_5836_1_537 B K H a p ec_h0 M Y c) (ec73929_5836_1_519 B K H a p ec_h0 d))))) h fun (q : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) (ec73929_5836_1_497 B K H a) (ZMod p) (ec73929_5836_1_488 p ec_h0)) (h : And (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_5836_1_497 B K H a) p (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) (ec73929_5836_1_496 B K H a) (ec73929_5836_1_246 B) r) (And (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_5836_1_497 B K H a) p (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) (ec73929_5836_1_492 B K) (ec73929_5836_1_246 B) q) (And (@Eq.{1} (ZMod p) (ec73929_5836_1_535 B K H a p ec_h0 x₀ r) (ec73929_5836_1_490 p ec_h0)) (@Eq.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0}
    (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) (ec73929_5836_1_497 B K H a) (ZMod p) (ec73929_5836_1_488 p ec_h0)) (ec73929_5836_1_531 B K H a p ec_h0 M) (ec73929_5836_1_528 B K H a p ec_h0 r (ec73929_5836_1_521 B K H a p ec_h0 q)))))) ↦ @And.casesOn.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_5836_1_558 B K H a) p (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) (ec73929_5836_1_559 B K H a) (ec73929_5836_1_246 B) r) (And (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_5836_1_558 B K H a) p (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) (ec73929_5836_1_553 B K) (ec73929_5836_1_246 B) q) (And (@Eq.{1} (ZMod p) (ec73929_5836_1_594 B K H a p ec_h0 x₀ r) (ec73929_5836_1_556 p ec_h0)) (@Eq.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun
    (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) (ec73929_5836_1_558 B K H a) (ZMod p) (ec73929_5836_1_550 p ec_h0)) (ec73929_5836_1_589 B K H a p ec_h0 M) (ec73929_5836_1_602 B K H a p ec_h0 r q)))) (fun (x : And (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_5836_1_558 B K H a) p (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) (ec73929_5836_1_559 B K H a) (ec73929_5836_1_246 B) r) (And (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_5836_1_558 B K H a) p (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) (ec73929_5836_1_553 B K) (ec73929_5836_1_246 B) q) (And (@Eq.{1} (ZMod p) (ec73929_5836_1_594 B K H a p ec_h0 x₀ r) (ec73929_5836_1_556 p ec_h0)) (@Eq.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i)))
    (ec73929_5836_1_558 B K H a) (ZMod p) (ec73929_5836_1_550 p ec_h0)) (ec73929_5836_1_589 B K H a p ec_h0 M) (ec73929_5836_1_602 B K H a p ec_h0 r q))))) ↦ @Exists.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_5836_1_608 B K H a) (ZMod p) (ec73929_5836_1_550 p ec_h0)) fun (c : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_5836_1_608 B K H a) (ZMod p) (ec73929_5836_1_550 p ec_h0)) ↦ @Exists.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_5836_1_610 B K H a) (ZMod p) (ec73929_5836_1_550 p ec_h0)) fun (d : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_5836_1_610 B K H a) (ZMod p) (ec73929_5836_1_550 p ec_h0)) ↦ And (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_5836_1_612 B K H a) p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_5836_1_557 B K H a) (ec73929_5836_1_163 B) c) (And (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_5836_1_612 B K H a) p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_5836_1_554 B K) (ec73929_5836_1_163 B) d) (And (@Eq.{1} (ZMod p) (ec73929_5836_1_588 B K H a p ec_h0 x₀ c) (ec73929_5836_1_556 p ec_h0)) (∀ (x : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int), @OAI.NumberTheory.ABC.Witt.Jet.{0, 0} p
    (ec73929_5836_1_612 B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ZMod p) (ZMod.commRing p) ec_h0 (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.center (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p (ec73929_5836_1_612 B K H a) ec_h0 (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.decode B K H a x)) (ec73929_5836_1_613 B K H a p) Y (ec73929_5836_1_592 B K H a p ec_h0 Z) → @OAI.NumberTheory.ABC.Witt.Jet.{0, 0} p (ec73929_5836_1_612 B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ZMod p) (ZMod.commRing p) ec_h0 (ec73929_5836_1_580 B K H a p ec_h0 x) (ec73929_5836_1_613 B K H a p) (ec73929_5836_1_598 B K H a p ec_h0 M Y c) (ec73929_5836_1_582 B K H a p ec_h0 d))))) h fun (hr : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_5836_1_558 B K H a) p (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) (ec73929_5836_1_559 B K H a) (ec73929_5836_1_246 B) r) (right : And (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_5836_1_558 B K H a) p (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin
    (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) (ec73929_5836_1_553 B K) (ec73929_5836_1_246 B) q) (And (@Eq.{1} (ZMod p) (ec73929_5836_1_594 B K H a p ec_h0 x₀ r) (ec73929_5836_1_556 p ec_h0)) (@Eq.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) (ec73929_5836_1_558 B K H a) (ZMod p) (ec73929_5836_1_550 p ec_h0)) (ec73929_5836_1_589 B K H a p ec_h0 M) (ec73929_5836_1_602 B K H a p ec_h0 r q)))) ↦ @And.casesOn.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_5836_1_622 B K H a) p (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) (ec73929_5836_1_617 B K) (ec73929_5836_1_246 B) q) (And (@Eq.{1} (ZMod p) (ec73929_5836_1_662 B K H a p ec_h0 x₀ r) (ec73929_5836_1_618 p ec_h0)) (@Eq.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i)))
    (ec73929_5836_1_622 B K H a) (ZMod p) (ec73929_5836_1_616 p ec_h0)) (ec73929_5836_1_653 B K H a p ec_h0 M) (ec73929_5836_1_666 B K H a p ec_h0 r q))) (fun (x : And (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_5836_1_622 B K H a) p (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) (ec73929_5836_1_617 B K) (ec73929_5836_1_246 B) q) (And (@Eq.{1} (ZMod p) (ec73929_5836_1_662 B K H a p ec_h0 x₀ r) (ec73929_5836_1_618 p ec_h0)) (@Eq.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) (ec73929_5836_1_622 B K H a) (ZMod p) (ec73929_5836_1_616 p ec_h0)) (ec73929_5836_1_653 B K H a p ec_h0 M) (ec73929_5836_1_666 B K H a p ec_h0 r q)))) ↦ @Exists.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_5836_1_669 B K H a) (ZMod p) (ec73929_5836_1_616 p ec_h0)) fun (c : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_5836_1_669 B K H a) (ZMod p) (ec73929_5836_1_616 p ec_h0)) ↦ @Exists.{1}
    (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_5836_1_671 B K H a) (ZMod p) (ec73929_5836_1_616 p ec_h0)) fun (d : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_5836_1_671 B K H a) (ZMod p) (ec73929_5836_1_616 p ec_h0)) ↦ And (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_5836_1_673 B K H a) p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_5836_1_623 B K H a) (ec73929_5836_1_163 B) c) (And (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_5836_1_673 B K H a) p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_5836_1_620 B K) (ec73929_5836_1_163 B) d) (And (@Eq.{1} (ZMod p) (ec73929_5836_1_652 B K H a p ec_h0 x₀ c) (ec73929_5836_1_618 p ec_h0)) (∀ (x : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int), @OAI.NumberTheory.ABC.Witt.Jet.{0, 0} p (ec73929_5836_1_673 B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ZMod p) (ZMod.commRing p) ec_h0 (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.center (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p (ec73929_5836_1_673 B K H a) ec_h0 (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.decode B K H a x)) (ec73929_5836_1_674 B K H a p) Y (ec73929_5836_1_647 B K H a p ec_h0 Z) → @OAI.NumberTheory.ABC.Witt.Jet.{0, 0} p
    (ec73929_5836_1_673 B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ZMod p) (ZMod.commRing p) ec_h0 (ec73929_5836_1_644 B K H a p ec_h0 x) (ec73929_5836_1_674 B K H a p) (ec73929_5836_1_661 B K H a p ec_h0 M Y c) (ec73929_5836_1_582 B K H a p ec_h0 d))))) right fun (hq : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_5836_1_622 B K H a) p (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) (ec73929_5836_1_617 B K) (ec73929_5836_1_246 B) q) (right : And (@Eq.{1} (ZMod p) (ec73929_5836_1_662 B K H a p ec_h0 x₀ r) (ec73929_5836_1_618 p ec_h0)) (@Eq.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) (ec73929_5836_1_622 B K H a) (ZMod p) (ec73929_5836_1_616 p ec_h0)) (ec73929_5836_1_653 B K H a p ec_h0 M) (ec73929_5836_1_666 B K H a p ec_h0 r q))) ↦ @And.casesOn.{0} (@Eq.{1} (ZMod p) (ec73929_5836_1_726 B K H a p ec_h0 x₀ r) (ec73929_5836_1_676 p ec_h0)) (@Eq.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun
    (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) (ec73929_5836_1_684 B K H a) (ZMod p) (ec73929_5836_1_680 p ec_h0)) (ec73929_5836_1_712 B K H a p ec_h0 M) (ec73929_5836_1_718 B K H a p ec_h0 r q)) (fun (x : And (@Eq.{1} (ZMod p) (ec73929_5836_1_726 B K H a p ec_h0 x₀ r) (ec73929_5836_1_676 p ec_h0)) (@Eq.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) (ec73929_5836_1_684 B K H a) (ZMod p) (ec73929_5836_1_680 p ec_h0)) (ec73929_5836_1_712 B K H a p ec_h0 M) (ec73929_5836_1_718 B K H a p ec_h0 r q))) ↦ @Exists.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_5836_1_730 B K H a) (ZMod p) (ec73929_5836_1_680 p ec_h0)) fun (c : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_5836_1_730 B K H a) (ZMod p) (ec73929_5836_1_680 p ec_h0)) ↦ @Exists.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_5836_1_732 B K H a) (ZMod p) (ec73929_5836_1_680 p ec_h0)) fun (d : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a)
    (ec73929_5836_1_732 B K H a) (ZMod p) (ec73929_5836_1_680 p ec_h0)) ↦ And (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_5836_1_734 B K H a) p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_5836_1_683 B K H a) (ec73929_5836_1_163 B) c) (And (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_5836_1_734 B K H a) p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_5836_1_679 B K) (ec73929_5836_1_163 B) d) (And (@Eq.{1} (ZMod p) (ec73929_5836_1_708 B K H a p ec_h0 x₀ c) (ec73929_5836_1_676 p ec_h0)) (∀ (x : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int), @OAI.NumberTheory.ABC.Witt.Jet.{0, 0} p (ec73929_5836_1_734 B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ZMod p) (ZMod.commRing p) ec_h0 (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.center (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p (ec73929_5836_1_734 B K H a) ec_h0 (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.decode B K H a x)) (ec73929_5836_1_735 B K H a p) Y (ec73929_5836_1_715 B K H a p ec_h0 Z) → @OAI.NumberTheory.ABC.Witt.Jet.{0, 0} p (ec73929_5836_1_734 B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ZMod p) (ZMod.commRing p) ec_h0 (ec73929_5836_1_707 B K H a p ec_h0 x) (ec73929_5836_1_735 B K H a p) (ec73929_5836_1_721 B K H a p ec_h0 M Y c)
    (ec73929_5836_1_582 B K H a p ec_h0 d))))) right fun (zero : @Eq.{1} (ZMod p) (ec73929_5836_1_726 B K H a p ec_h0 x₀ r) (ec73929_5836_1_676 p ec_h0)) (mq : @Eq.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) (ec73929_5836_1_684 B K H a) (ZMod p) (ec73929_5836_1_680 p ec_h0)) (ec73929_5836_1_712 B K H a p ec_h0 M) (ec73929_5836_1_718 B K H a p ec_h0 r q)) ↦ @ec73929_5836_1_755 B K H a p ec_h0 (fun (c : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_5836_1_744 B K H a) (ZMod p) (ec73929_5836_1_737 p ec_h0)) ↦ @Exists.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_5836_1_789 B K H a) (ZMod p) (ec73929_5836_1_737 p ec_h0)) fun (d : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_5836_1_789 B K H a) (ZMod p) (ec73929_5836_1_737 p ec_h0)) ↦ And (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_5836_1_791 B K H a) p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_5836_1_745 B K H a) (ec73929_5836_1_163 B) c) (And (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds
    (ec73929_5836_1_791 B K H a) p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_5836_1_741 B K) (ec73929_5836_1_163 B) d) (And (@Eq.{1} (ZMod p) (ec73929_5836_1_773 B K H a p ec_h0 x₀ c) (ec73929_5836_1_739 p ec_h0)) (∀ (x : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int), @OAI.NumberTheory.ABC.Witt.Jet.{0, 0} p (ec73929_5836_1_791 B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ZMod p) (ZMod.commRing p) ec_h0 (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.center (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p (ec73929_5836_1_791 B K H a) ec_h0 (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.decode B K H a x)) (ec73929_5836_1_792 B K H a p) Y (ec73929_5836_1_770 B K H a p ec_h0 Z) → @OAI.NumberTheory.ABC.Witt.Jet.{0, 0} p (ec73929_5836_1_791 B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ZMod p) (ZMod.commRing p) ec_h0 (ec73929_5836_1_766 B K H a p ec_h0 x) (ec73929_5836_1_792 B K H a p) (ec73929_5836_1_781 B K H a p ec_h0 M Y c) (ec73929_5836_1_582 B K H a p ec_h0 d))))) (ec73929_5836_1_779 B K H a p ec_h0 Y r) (@ec73929_5836_1_755 B K H a p ec_h0 (fun (d : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_5836_1_744 B K H a) (ZMod p) (ec73929_5836_1_737 p ec_h0)) ↦ And (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds
    (ec73929_5836_1_793 B K H a) p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_5836_1_745 B K H a) (ec73929_5836_1_163 B) (ec73929_5836_1_795 B K H a p ec_h0 Y r)) (And (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_5836_1_793 B K H a) p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_5836_1_741 B K) (ec73929_5836_1_163 B) d) (And (@Eq.{1} (ZMod p) (ec73929_5836_1_773 B K H a p ec_h0 x₀ (ec73929_5836_1_795 B K H a p ec_h0 Y r)) (ec73929_5836_1_739 p ec_h0)) (∀ (x : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int), @OAI.NumberTheory.ABC.Witt.Jet.{0, 0} p (ec73929_5836_1_793 B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ZMod p) (ZMod.commRing p) ec_h0 (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.center (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p (ec73929_5836_1_793 B K H a) ec_h0 (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.decode B K H a x)) (ec73929_5836_1_794 B K H a p) Y (ec73929_5836_1_770 B K H a p ec_h0 Z) → @OAI.NumberTheory.ABC.Witt.Jet.{0, 0} p (ec73929_5836_1_793 B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ZMod p) (ZMod.commRing p) ec_h0 (ec73929_5836_1_766 B K H a p ec_h0 x) (ec73929_5836_1_794 B K H a p) (ec73929_5836_1_781 B K H a p ec_h0 M Y (ec73929_5836_1_795 B K H a p ec_h0 Y r)) (ec73929_5836_1_582 B K H a p ec_h0 d)))))
    (ec73929_5836_1_783 B K H a p ec_h0 Z q) (@And.intro (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_5836_1_744 B K H a) p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_5836_1_745 B K H a) (ec73929_5836_1_163 B) (ec73929_5836_1_779 B K H a p ec_h0 Y r)) (And (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_5836_1_744 B K H a) p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_5836_1_741 B K) (ec73929_5836_1_163 B) (ec73929_5836_1_783 B K H a p ec_h0 Z q)) (And (@Eq.{1} (ZMod p) (ec73929_5836_1_773 B K H a p ec_h0 x₀ (ec73929_5836_1_779 B K H a p ec_h0 Y r)) (ec73929_5836_1_739 p ec_h0)) (∀ (x : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int), @OAI.NumberTheory.ABC.Witt.Jet.{0, 0} p (ec73929_5836_1_744 B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ZMod p) (ZMod.commRing p) ec_h0 (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.center (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p (ec73929_5836_1_744 B K H a) ec_h0 (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.decode B K H a x)) (ec73929_5836_1_751 B K H a p) Y (ec73929_5836_1_770 B K H a p ec_h0 Z) → @OAI.NumberTheory.ABC.Witt.Jet.{0, 0} p (ec73929_5836_1_744 B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ZMod p) (ZMod.commRing p) ec_h0
    (ec73929_5836_1_766 B K H a p ec_h0 x) (ec73929_5836_1_751 B K H a p) (ec73929_5836_1_781 B K H a p ec_h0 M Y (ec73929_5836_1_779 B K H a p ec_h0 Y r)) (ec73929_5836_1_785 B K H a p ec_h0 Z q)))) (@ec73929_5836_1_748 B K H a p (ec73929_5836_1_373 B K H a) (ec73929_5836_1_328 B) (ec73929_5836_1_745 B K H a) (ec73929_5836_1_163 B) (ec73929_5836_1_747 B K H a p r (ec73929_5836_1_771 B K H a p ec_h0 Y)) (@ec73929_5836_1_752 B K H a p (ec73929_5836_1_559 B K H a) (ec73929_5836_1_246 B) (ec73929_5836_1_262 B K H a) (ec73929_5836_1_246 B) r (ec73929_5836_1_771 B K H a p ec_h0 Y) hr (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.cost B K H a p ec_h0 g Y hY (ec73929_5836_1_228 B K H a) hy)) (ec73929_5836_1_487 B K H a g) (ec73929_5836_1_382 B)) (@And.intro (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_5836_1_744 B K H a) p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_5836_1_741 B K) (ec73929_5836_1_163 B) (ec73929_5836_1_783 B K H a p ec_h0 Z q)) (And (@Eq.{1} (ZMod p) (ec73929_5836_1_773 B K H a p ec_h0 x₀ (ec73929_5836_1_779 B K H a p ec_h0 Y r)) (ec73929_5836_1_739 p ec_h0)) (∀ (x : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int), @OAI.NumberTheory.ABC.Witt.Jet.{0, 0} p (ec73929_5836_1_744 B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ZMod p) (ZMod.commRing p) ec_h0 (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.center (Option.{0}
    (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p (ec73929_5836_1_744 B K H a) ec_h0 (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.decode B K H a x)) (ec73929_5836_1_751 B K H a p) Y (ec73929_5836_1_770 B K H a p ec_h0 Z) → @OAI.NumberTheory.ABC.Witt.Jet.{0, 0} p (ec73929_5836_1_744 B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ZMod p) (ZMod.commRing p) ec_h0 (ec73929_5836_1_766 B K H a p ec_h0 x) (ec73929_5836_1_751 B K H a p) (ec73929_5836_1_781 B K H a p ec_h0 M Y (ec73929_5836_1_779 B K H a p ec_h0 Y r)) (ec73929_5836_1_785 B K H a p ec_h0 Z q))) (@ec73929_5836_1_748 B K H a p (ec73929_5836_1_86 (ec73929_5836_1_742 B K) (ec73929_5836_1_742 B K)) (ec73929_5836_1_328 B) (ec73929_5836_1_741 B K) (ec73929_5836_1_163 B) (ec73929_5836_1_747 B K H a p q (ec73929_5836_1_774 B K H a p ec_h0 Z)) (@ec73929_5836_1_752 B K H a p (ec73929_5836_1_742 B K) (ec73929_5836_1_246 B) (ec73929_5836_1_742 B K) (ec73929_5836_1_246 B) q (ec73929_5836_1_774 B K H a p ec_h0 Z) hq (@ec73929_5836_1_96 B K H a p ec_h0 g Z hZ)) (@ec73929_5836_1_45 (ec73929_5836_1_153 (ec73929_5836_1_736 B K) (ec73929_5836_1_736 B K)) (ec73929_5836_1_741 B K) (ec73929_5836_1_192 (ec73929_5836_1_741 B K))) (ec73929_5836_1_382 B)) (@And.intro (@Eq.{1} (ZMod p) (ec73929_5836_1_773 B K H a p ec_h0 x₀ (ec73929_5836_1_779 B K H a p ec_h0 Y r)) (ec73929_5836_1_739 p ec_h0)) (∀ (x : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int), @OAI.NumberTheory.ABC.Witt.Jet.{0, 0} p
    (ec73929_5836_1_744 B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ZMod p) (ZMod.commRing p) ec_h0 (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.center (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p (ec73929_5836_1_744 B K H a) ec_h0 (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.decode B K H a x)) (ec73929_5836_1_751 B K H a p) Y (ec73929_5836_1_770 B K H a p ec_h0 Z) → @OAI.NumberTheory.ABC.Witt.Jet.{0, 0} p (ec73929_5836_1_744 B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ZMod p) (ZMod.commRing p) ec_h0 (ec73929_5836_1_766 B K H a p ec_h0 x) (ec73929_5836_1_751 B K H a p) (ec73929_5836_1_781 B K H a p ec_h0 M Y (ec73929_5836_1_779 B K H a p ec_h0 Y r)) (ec73929_5836_1_785 B K H a p ec_h0 Z q)) (@Eq.mpr.{0} (@Eq.{1} (ZMod p) (ec73929_5836_1_773 B K H a p ec_h0 x₀ (ec73929_5836_1_779 B K H a p ec_h0 Y r)) (ec73929_5836_1_739 p ec_h0)) (@Eq.{1} (ZMod p) (ec73929_5836_1_787 B K H a p ec_h0 x₀ Y r) (ec73929_5836_1_739 p ec_h0)) (@id.{0} (@Eq.{1} Prop (@Eq.{1} (ZMod p) (ec73929_5836_1_773 B K H a p ec_h0 x₀ (ec73929_5836_1_779 B K H a p ec_h0 Y r)) (ec73929_5836_1_739 p ec_h0)) (@Eq.{1} (ZMod p) (ec73929_5836_1_787 B K H a p ec_h0 x₀ Y r) (ec73929_5836_1_739 p ec_h0))) (@ec73929_5836_1_60 p (ec73929_5836_1_773 B K H a p ec_h0 x₀ (@ec73929_5836_1_168 B K H a p (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a)
    (ec73929_5836_1_744 B K H a) (ZMod p) (ec73929_5836_1_67 p)) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_5836_1_744 B K H a) (ZMod p) (ec73929_5836_1_67 p)) (ec73929_5836_1_166 B K H a p (ec73929_5836_1_754 B K H a p ec_h0)) r (ec73929_5836_1_771 B K H a p ec_h0 Y))) (ec73929_5836_1_787 B K H a p ec_h0 x₀ Y r) (fun (_a : ZMod p) ↦ @Eq.{1} (ZMod p) _a (ec73929_5836_1_739 p ec_h0)) (@map_mul.{0, 0, 0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_5836_1_744 B K H a) (ZMod p) (ec73929_5836_1_67 p)) (ZMod p) (@AlgHom.{0, 0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_5836_1_744 B K H a) (ZMod p) (ec73929_5836_1_67 p)) (ZMod p) (ec73929_5836_1_67 p) (ec73929_5836_1_749 B K H a p) (ec73929_5836_1_93 p) (ec73929_5836_1_746 B K H a p) (ec73929_5836_1_98 p)) (ec73929_5836_1_754 B K H a p ec_h0) (ec73929_5836_1_162 p ec_h0) (ec73929_5836_1_750 B K H a p) (@NonUnitalAlgSemiHomClass.toMulHomClass.{0, 0, 0, 0, 0} (@AlgHom.{0, 0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_5836_1_744 B K H a) (ZMod p) (ec73929_5836_1_67 p)) (ZMod p) (ec73929_5836_1_67 p) (ec73929_5836_1_749 B K H a p) (ec73929_5836_1_93 p) (ec73929_5836_1_746 B K H a p) (ec73929_5836_1_98 p)) (ZMod p)
    (ZMod p) (ec73929_5836_1_110 p) (ec73929_5836_1_110 p) (ec73929_5836_1_17 p (ec73929_5836_1_2 p (ec73929_5836_1_42 p (ec73929_5836_1_110 p)))) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_5836_1_744 B K H a) (ZMod p) (ec73929_5836_1_67 p)) (ZMod p) (@NonAssocSemiring.toNonUnitalNonAssocSemiring.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_5836_1_744 B K H a) (ZMod p) (ec73929_5836_1_67 p)) (@Semiring.toNonAssocSemiring.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_5836_1_744 B K H a) (ZMod p) (ec73929_5836_1_67 p)) (ec73929_5836_1_749 B K H a p))) (@NonAssocSemiring.toNonUnitalNonAssocSemiring.{0} (ZMod p) (@Semiring.toNonAssocSemiring.{0} (ZMod p) (ec73929_5836_1_743 p ec_h0))) (@ec73929_5836_1_50 p (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_5836_1_744 B K H a) (ZMod p) (ec73929_5836_1_67 p)) (ec73929_5836_1_93 p) (@Semiring.toAddCommMonoid.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_5836_1_744 B K H a) (ZMod p) (ec73929_5836_1_67 p)) (ec73929_5836_1_749 B K H a p)) (@ec73929_5836_1_26 p (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a)
    (ec73929_5836_1_744 B K H a) (ZMod p) (ec73929_5836_1_67 p)) (ec73929_5836_1_67 p) (ec73929_5836_1_749 B K H a p) (ec73929_5836_1_746 B K H a p))) (@ec73929_5836_1_50 p (ZMod p) (ec73929_5836_1_93 p) (@Semiring.toAddCommMonoid.{0} (ZMod p) (ec73929_5836_1_743 p ec_h0)) (@ec73929_5836_1_26 p (ZMod p) (ec73929_5836_1_67 p) (ec73929_5836_1_743 p ec_h0) (ec73929_5836_1_98 p))) (ec73929_5836_1_750 B K H a p) (@AlgHom.instNonUnitalAlgHomClassOfAlgHomClass.{0, 0, 0, 0} (@AlgHom.{0, 0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_5836_1_744 B K H a) (ZMod p) (ec73929_5836_1_67 p)) (ZMod p) (ec73929_5836_1_67 p) (ec73929_5836_1_749 B K H a p) (ec73929_5836_1_93 p) (ec73929_5836_1_746 B K H a p) (ec73929_5836_1_98 p)) (ZMod p) (ec73929_5836_1_67 p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_5836_1_744 B K H a) (ZMod p) (ec73929_5836_1_67 p)) (ZMod p) (ec73929_5836_1_749 B K H a p) (ec73929_5836_1_743 p ec_h0) (ec73929_5836_1_746 B K H a p) (ec73929_5836_1_98 p) (ec73929_5836_1_750 B K H a p) (@ec73929_5836_1_8 p (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_5836_1_744 B K H a) (ZMod p) (ec73929_5836_1_67 p)) (ZMod p) (ec73929_5836_1_67 p) (ec73929_5836_1_749 B K H a p) (ec73929_5836_1_93 p) (ec73929_5836_1_746 B K H a p) (ec73929_5836_1_98 p)))) (ec73929_5836_1_237 B K H a p ec_h0 x₀) r
    (ec73929_5836_1_771 B K H a p ec_h0 Y)))) (@Eq.mpr.{0} (@Eq.{1} (ZMod p) (ec73929_5836_1_787 B K H a p ec_h0 x₀ Y r) (ec73929_5836_1_739 p ec_h0)) (@Eq.{1} (ZMod p) (ec73929_5836_1_738 p ec_h0 (ec73929_5836_1_739 p ec_h0) (ec73929_5836_1_784 B K H a p ec_h0 x₀ Y)) (ec73929_5836_1_739 p ec_h0)) (@id.{0} (@Eq.{1} Prop (@Eq.{1} (ZMod p) (ec73929_5836_1_787 B K H a p ec_h0 x₀ Y r) (ec73929_5836_1_739 p ec_h0)) (@Eq.{1} (ZMod p) (ec73929_5836_1_738 p ec_h0 (ec73929_5836_1_739 p ec_h0) (ec73929_5836_1_784 B K H a p ec_h0 x₀ Y)) (ec73929_5836_1_739 p ec_h0))) (@ec73929_5836_1_60 p (ec73929_5836_1_726 B K H a p ec_h0 x₀ r) (ec73929_5836_1_739 p ec_h0) (fun (_a : ZMod p) ↦ @Eq.{1} (ZMod p) (ec73929_5836_1_738 p ec_h0 _a (ec73929_5836_1_784 B K H a p ec_h0 x₀ Y)) (ec73929_5836_1_739 p ec_h0)) zero)) (@Eq.mpr.{0} (@Eq.{1} (ZMod p) (ec73929_5836_1_738 p ec_h0 (ec73929_5836_1_739 p ec_h0) (ec73929_5836_1_784 B K H a p ec_h0 x₀ Y)) (ec73929_5836_1_739 p ec_h0)) (@Eq.{1} (ZMod p) (ec73929_5836_1_739 p ec_h0) (ec73929_5836_1_739 p ec_h0)) ((by (try delta Distrib.toMul instDistribOfSemiring); exact (@ec73929_5836_1_60 p (ec73929_5836_1_88 p (ec73929_5836_1_0 p (@MulZeroClass.toMul.{0} (ZMod p) (ec73929_5836_1_740 p ec_h0))) (ec73929_5836_1_739 p ec_h0) (ec73929_5836_1_784 B K H a p ec_h0 x₀ Y)) (ec73929_5836_1_739 p ec_h0) (fun (_a : ZMod p) ↦ @Eq.{1} (ZMod p) _a (ec73929_5836_1_739 p ec_h0)) (@MulZeroClass.zero_mul.{0} (ZMod p) (ec73929_5836_1_740 p ec_h0) (ec73929_5836_1_784 B K H a p ec_h0 x₀ Y)))))
    (@Eq.refl.{1} (ZMod p) (ec73929_5836_1_739 p ec_h0))))) fun (x : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) (h : @OAI.NumberTheory.ABC.Witt.Jet.{0, 0} p (ec73929_5836_1_744 B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ZMod p) (ZMod.commRing p) ec_h0 (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.center (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p (ec73929_5836_1_744 B K H a) ec_h0 (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.decode B K H a x)) (ec73929_5836_1_751 B K H a p) Y (ec73929_5836_1_770 B K H a p ec_h0 Z)) ↦ @Eq.mpr.{0} (@OAI.NumberTheory.ABC.Witt.Jet.{0, 0} p (ec73929_5836_1_797 B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ZMod p) (ZMod.commRing p) ec_h0 (ec73929_5836_1_815 B K H a p ec_h0 x) (ec73929_5836_1_798 B K H a p) (ec73929_5836_1_781 B K H a p ec_h0 M Y (ec73929_5836_1_820 B K H a p ec_h0 Y r)) (ec73929_5836_1_825 B K H a p ec_h0 Z q)) (@OAI.NumberTheory.ABC.Witt.Jet.{0, 0} p (ec73929_5836_1_797 B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ZMod p) (ZMod.commRing p) ec_h0 (ec73929_5836_1_815 B K H a p ec_h0 x) (ec73929_5836_1_798 B K H a p) (ec73929_5836_1_809 B K H a p ec_h0 (ec73929_5836_1_827 B K H a p ec_h0 M Y) (ec73929_5836_1_820 B K H a p ec_h0 Y r)) (ec73929_5836_1_825 B K H a p ec_h0 Z q)) (@id.{0} (@Eq.{1} Prop (@OAI.NumberTheory.ABC.Witt.Jet.{0, 0} p
    (ec73929_5836_1_797 B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ZMod p) (ZMod.commRing p) ec_h0 (ec73929_5836_1_815 B K H a p ec_h0 x) (ec73929_5836_1_798 B K H a p) (ec73929_5836_1_781 B K H a p ec_h0 M Y (ec73929_5836_1_820 B K H a p ec_h0 Y r)) (ec73929_5836_1_825 B K H a p ec_h0 Z q)) (@OAI.NumberTheory.ABC.Witt.Jet.{0, 0} p (ec73929_5836_1_797 B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ZMod p) (ZMod.commRing p) ec_h0 (ec73929_5836_1_815 B K H a p ec_h0 x) (ec73929_5836_1_798 B K H a p) (ec73929_5836_1_809 B K H a p ec_h0 (ec73929_5836_1_827 B K H a p ec_h0 M Y) (ec73929_5836_1_820 B K H a p ec_h0 Y r)) (ec73929_5836_1_825 B K H a p ec_h0 Z q))) (@ec73929_5836_1_810 B K H a p ec_h0 (ec73929_5836_1_438 B K H a p ec_h0 M Y) (ec73929_5836_1_827 B K H a p ec_h0 M Y) (fun (_a : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_5836_1_797 B K H a) (ZMod p) (ec73929_5836_1_796 p ec_h0)) ↦ @OAI.NumberTheory.ABC.Witt.Jet.{0, 0} p (ec73929_5836_1_797 B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ZMod p) (ZMod.commRing p) ec_h0 (ec73929_5836_1_815 B K H a p ec_h0 x) (ec73929_5836_1_798 B K H a p) (ec73929_5836_1_809 B K H a p ec_h0 _a (ec73929_5836_1_820 B K H a p ec_h0 Y r)) (ec73929_5836_1_825 B K H a p ec_h0 Z q)) (@map_mul.{0, 0, 0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a))
    (ec73929_5836_1_797 B K H a) (ZMod p) (ec73929_5836_1_796 p ec_h0)) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_5836_1_797 B K H a) (ZMod p) (ec73929_5836_1_796 p ec_h0)) (@AlgHom.{0, 0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_5836_1_797 B K H a) (ZMod p) (ec73929_5836_1_796 p ec_h0)) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_5836_1_797 B K H a) (ZMod p) (ec73929_5836_1_796 p ec_h0)) (ec73929_5836_1_796 p ec_h0) (ec73929_5836_1_253 B K H a p ec_h0) (ec73929_5836_1_800 B K H a p ec_h0) (ec73929_5836_1_295 B K H a p ec_h0) (ec73929_5836_1_289 B K H a p ec_h0)) (ec73929_5836_1_254 B K H a p ec_h0) (ec73929_5836_1_811 B K H a p ec_h0) (ec73929_5836_1_807 B K H a p ec_h0) (ec73929_5836_1_804 B K H a p ec_h0) (ec73929_5836_1_805 B K H a p ec_h0) M Y))) (@Eq.mpr.{0} (@OAI.NumberTheory.ABC.Witt.Jet.{0, 0} p (ec73929_5836_1_797 B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ZMod p) (ZMod.commRing p) ec_h0 (ec73929_5836_1_815 B K H a p ec_h0 x) (ec73929_5836_1_798 B K H a p) (ec73929_5836_1_809 B K H a p ec_h0 (ec73929_5836_1_827 B K H a p ec_h0 M Y) (ec73929_5836_1_820 B K H a p ec_h0 Y r)) (ec73929_5836_1_825 B K H a p ec_h0 Z q)) (@OAI.NumberTheory.ABC.Witt.Jet.{0, 0} p (ec73929_5836_1_797 B K H a)
    (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ZMod p) (ZMod.commRing p) ec_h0 (ec73929_5836_1_815 B K H a p ec_h0 x) (ec73929_5836_1_798 B K H a p) (ec73929_5836_1_809 B K H a p ec_h0 (ec73929_5836_1_802 B K H a p ec_h0 (ec73929_5836_1_824 B K H a p ec_h0 r q) (ec73929_5836_1_818 B K H a p ec_h0 Y)) (ec73929_5836_1_820 B K H a p ec_h0 Y r)) (ec73929_5836_1_825 B K H a p ec_h0 Z q)) (@id.{0} (@Eq.{1} Prop (@OAI.NumberTheory.ABC.Witt.Jet.{0, 0} p (ec73929_5836_1_797 B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ZMod p) (ZMod.commRing p) ec_h0 (ec73929_5836_1_815 B K H a p ec_h0 x) (ec73929_5836_1_798 B K H a p) (ec73929_5836_1_809 B K H a p ec_h0 (ec73929_5836_1_827 B K H a p ec_h0 M Y) (ec73929_5836_1_820 B K H a p ec_h0 Y r)) (ec73929_5836_1_825 B K H a p ec_h0 Z q)) (@OAI.NumberTheory.ABC.Witt.Jet.{0, 0} p (ec73929_5836_1_797 B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ZMod p) (ZMod.commRing p) ec_h0 (ec73929_5836_1_815 B K H a p ec_h0 x) (ec73929_5836_1_798 B K H a p) (ec73929_5836_1_809 B K H a p ec_h0 (ec73929_5836_1_802 B K H a p ec_h0 (ec73929_5836_1_824 B K H a p ec_h0 r q) (ec73929_5836_1_818 B K H a p ec_h0 Y)) (ec73929_5836_1_820 B K H a p ec_h0 Y r)) (ec73929_5836_1_825 B K H a p ec_h0 Z q))) (@congrArg.{1, 1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin
    (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) (ec73929_5836_1_797 B K H a) (ZMod p) (ec73929_5836_1_796 p ec_h0)) Prop (ec73929_5836_1_712 B K H a p ec_h0 M) (ec73929_5836_1_824 B K H a p ec_h0 r q) (fun (_a : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) (ec73929_5836_1_797 B K H a) (ZMod p) (ec73929_5836_1_796 p ec_h0)) ↦ @OAI.NumberTheory.ABC.Witt.Jet.{0, 0} p (ec73929_5836_1_797 B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ZMod p) (ZMod.commRing p) ec_h0 (ec73929_5836_1_815 B K H a p ec_h0 x) (ec73929_5836_1_798 B K H a p) (ec73929_5836_1_809 B K H a p ec_h0 (ec73929_5836_1_802 B K H a p ec_h0 _a (ec73929_5836_1_818 B K H a p ec_h0 Y)) (ec73929_5836_1_820 B K H a p ec_h0 Y r)) (ec73929_5836_1_825 B K H a p ec_h0 Z q)) mq)) (@Eq.mpr.{0} (@OAI.NumberTheory.ABC.Witt.Jet.{0, 0} p (ec73929_5836_1_797 B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ZMod p) (ZMod.commRing p) ec_h0 (ec73929_5836_1_815 B K H a p ec_h0 x) (ec73929_5836_1_798 B K H a p) (ec73929_5836_1_809 B K H a p ec_h0 (ec73929_5836_1_802 B K H a p ec_h0 (ec73929_5836_1_824 B K H a p ec_h0 r q) (ec73929_5836_1_818 B K H a p ec_h0 Y)) (ec73929_5836_1_820 B K H a p ec_h0 Y r))
    (ec73929_5836_1_825 B K H a p ec_h0 Z q)) (@OAI.NumberTheory.ABC.Witt.Jet.{0, 0} p (ec73929_5836_1_797 B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ZMod p) (ZMod.commRing p) ec_h0 (ec73929_5836_1_815 B K H a p ec_h0 x) (ec73929_5836_1_798 B K H a p) (ec73929_5836_1_809 B K H a p ec_h0 (ec73929_5836_1_828 B K H a p ec_h0 Y r q) (ec73929_5836_1_820 B K H a p ec_h0 Y r)) (ec73929_5836_1_825 B K H a p ec_h0 Z q)) (@id.{0} (@Eq.{1} Prop (@OAI.NumberTheory.ABC.Witt.Jet.{0, 0} p (ec73929_5836_1_797 B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ZMod p) (ZMod.commRing p) ec_h0 (ec73929_5836_1_815 B K H a p ec_h0 x) (ec73929_5836_1_798 B K H a p) (ec73929_5836_1_809 B K H a p ec_h0 (ec73929_5836_1_802 B K H a p ec_h0 (ec73929_5836_1_824 B K H a p ec_h0 r q) (ec73929_5836_1_818 B K H a p ec_h0 Y)) (ec73929_5836_1_820 B K H a p ec_h0 Y r)) (ec73929_5836_1_825 B K H a p ec_h0 Z q)) (@OAI.NumberTheory.ABC.Witt.Jet.{0, 0} p (ec73929_5836_1_797 B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ZMod p) (ZMod.commRing p) ec_h0 (ec73929_5836_1_815 B K H a p ec_h0 x) (ec73929_5836_1_798 B K H a p) (ec73929_5836_1_809 B K H a p ec_h0 (ec73929_5836_1_828 B K H a p ec_h0 Y r q) (ec73929_5836_1_820 B K H a p ec_h0 Y r)) (ec73929_5836_1_825 B K H a p ec_h0 Z q))) (@ec73929_5836_1_810 B K H a p ec_h0 (ec73929_5836_1_802 B K H a p ec_h0 (ec73929_5836_1_575 B K H a p ec_h0 r (ec73929_5836_1_819 B K H a p ec_h0 q))
    (ec73929_5836_1_818 B K H a p ec_h0 Y)) (ec73929_5836_1_828 B K H a p ec_h0 Y r q) (fun (_a : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_5836_1_797 B K H a) (ZMod p) (ec73929_5836_1_796 p ec_h0)) ↦ @OAI.NumberTheory.ABC.Witt.Jet.{0, 0} p (ec73929_5836_1_797 B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ZMod p) (ZMod.commRing p) ec_h0 (ec73929_5836_1_815 B K H a p ec_h0 x) (ec73929_5836_1_798 B K H a p) (ec73929_5836_1_809 B K H a p ec_h0 _a (ec73929_5836_1_820 B K H a p ec_h0 Y r)) (ec73929_5836_1_825 B K H a p ec_h0 Z q)) (@add_mul.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_5836_1_797 B K H a) (ZMod p) (ec73929_5836_1_796 p ec_h0)) (ec73929_5836_1_811 B K H a p ec_h0) (ec73929_5836_1_363 B K H a p ec_h0) (@Distrib.rightDistribClass.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_5836_1_797 B K H a) (ZMod p) (ec73929_5836_1_796 p ec_h0)) (@instDistribOfSemiring.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_5836_1_797 B K H a) (ZMod p) (ec73929_5836_1_796 p ec_h0)) (ec73929_5836_1_800 B K H a p ec_h0))) r (ec73929_5836_1_819 B K H a p ec_h0 q) (ec73929_5836_1_818 B K H a p ec_h0 Y)))) (@Eq.mpr.{0} (@OAI.NumberTheory.ABC.Witt.Jet.{0, 0} p
    (ec73929_5836_1_797 B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ZMod p) (ZMod.commRing p) ec_h0 (ec73929_5836_1_815 B K H a p ec_h0 x) (ec73929_5836_1_798 B K H a p) (ec73929_5836_1_809 B K H a p ec_h0 (ec73929_5836_1_828 B K H a p ec_h0 Y r q) (ec73929_5836_1_820 B K H a p ec_h0 Y r)) (ec73929_5836_1_825 B K H a p ec_h0 Z q)) (@OAI.NumberTheory.ABC.Witt.Jet.{0, 0} p (ec73929_5836_1_797 B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ZMod p) (ZMod.commRing p) ec_h0 (ec73929_5836_1_815 B K H a p ec_h0 x) (ec73929_5836_1_798 B K H a p) (ec73929_5836_1_823 B K H a p ec_h0 Y q) (ec73929_5836_1_825 B K H a p ec_h0 Z q)) ((by (try delta AddGroupWithOne.toAddGroup Ring.toAddGroupWithOne AddMonoidAlgebra.ring Distrib.toAdd instDistribOfSemiring); exact (@ec73929_5836_1_810 B K H a p ec_h0 (ec73929_5836_1_276 B K H a p ec_h0 (ec73929_5836_1_182 B K H a p ec_h0 (ec73929_5836_1_185 B K H a p ec_h0 (ec73929_5836_1_799 B K H a p ec_h0))) (ec73929_5836_1_281 B K H a p ec_h0 (ec73929_5836_1_180 B K H a p ec_h0 (@AddZero.toAdd.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_5836_1_797 B K H a) (ZMod p) (ec73929_5836_1_796 p ec_h0)) (@AddZeroClass.toAddZero.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_5836_1_797 B K H a) (ZMod p) (ec73929_5836_1_796 p ec_h0)) (@AddMonoid.toAddZeroClass.{0}
    (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_5836_1_797 B K H a) (ZMod p) (ec73929_5836_1_796 p ec_h0)) (@SubNegMonoid.toAddMonoid.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_5836_1_797 B K H a) (ZMod p) (ec73929_5836_1_796 p ec_h0)) (ec73929_5836_1_799 B K H a p ec_h0)))))) (ec73929_5836_1_826 B K H a p ec_h0 Y r) (ec73929_5836_1_823 B K H a p ec_h0 Y q)) (ec73929_5836_1_826 B K H a p ec_h0 Y r)) (ec73929_5836_1_823 B K H a p ec_h0 Y q) (fun (_a : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_5836_1_797 B K H a) (ZMod p) (ec73929_5836_1_796 p ec_h0)) ↦ @OAI.NumberTheory.ABC.Witt.Jet.{0, 0} p (ec73929_5836_1_797 B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ZMod p) (ZMod.commRing p) ec_h0 (ec73929_5836_1_815 B K H a p ec_h0 x) (ec73929_5836_1_798 B K H a p) _a (ec73929_5836_1_825 B K H a p ec_h0 Z q)) (@add_sub_cancel_left.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_5836_1_797 B K H a) (ZMod p) (ec73929_5836_1_796 p ec_h0)) (ec73929_5836_1_207 B K H a p ec_h0) (ec73929_5836_1_826 B K H a p ec_h0 Y r) (ec73929_5836_1_823 B K H a p ec_h0 Y q))))) (@Eq.mpr.{0} (@OAI.NumberTheory.ABC.Witt.Jet.{0, 0} p (ec73929_5836_1_797 B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a)
    (ZMod p) (ZMod.commRing p) ec_h0 (ec73929_5836_1_815 B K H a p ec_h0 x) (ec73929_5836_1_798 B K H a p) (ec73929_5836_1_823 B K H a p ec_h0 Y q) (ec73929_5836_1_825 B K H a p ec_h0 Z q)) (@OAI.NumberTheory.ABC.Witt.Jet.{0, 0} p (ec73929_5836_1_797 B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ZMod p) (ZMod.commRing p) ec_h0 (ec73929_5836_1_815 B K H a p ec_h0 x) (ec73929_5836_1_798 B K H a p) (ec73929_5836_1_823 B K H a p ec_h0 Y q) (ec73929_5836_1_808 B K H a p ec_h0 (ec73929_5836_1_803 B K H a p ec_h0) (ec73929_5836_1_821 B K H a p ec_h0 Z q))) (@id.{0} (@Eq.{1} Prop (@OAI.NumberTheory.ABC.Witt.Jet.{0, 0} p (ec73929_5836_1_797 B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ZMod p) (ZMod.commRing p) ec_h0 (ec73929_5836_1_815 B K H a p ec_h0 x) (ec73929_5836_1_798 B K H a p) (ec73929_5836_1_823 B K H a p ec_h0 Y q) (ec73929_5836_1_825 B K H a p ec_h0 Z q)) (@OAI.NumberTheory.ABC.Witt.Jet.{0, 0} p (ec73929_5836_1_797 B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ZMod p) (ZMod.commRing p) ec_h0 (ec73929_5836_1_815 B K H a p ec_h0 x) (ec73929_5836_1_798 B K H a p) (ec73929_5836_1_823 B K H a p ec_h0 Y q) (ec73929_5836_1_808 B K H a p ec_h0 (ec73929_5836_1_803 B K H a p ec_h0) (ec73929_5836_1_821 B K H a p ec_h0 Z q)))) (@ec73929_5836_1_810 B K H a p ec_h0 (ec73929_5836_1_443 B K H a p ec_h0) (ec73929_5836_1_803 B K H a p ec_h0) (fun (_a : @OAI.NumberTheory.ABC.Witt.WP.{0, 0}
    (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_5836_1_797 B K H a) (ZMod p) (ec73929_5836_1_796 p ec_h0)) ↦ @OAI.NumberTheory.ABC.Witt.Jet.{0, 0} p (ec73929_5836_1_797 B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ZMod p) (ZMod.commRing p) ec_h0 (ec73929_5836_1_815 B K H a p ec_h0 x) (ec73929_5836_1_798 B K H a p) (ec73929_5836_1_823 B K H a p ec_h0 Y q) (ec73929_5836_1_808 B K H a p ec_h0 _a (ec73929_5836_1_821 B K H a p ec_h0 Z q))) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.pull_large B K H a p ec_h0))) (@Eq.mpr.{0} (@OAI.NumberTheory.ABC.Witt.Jet.{0, 0} p (ec73929_5836_1_797 B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ZMod p) (ZMod.commRing p) ec_h0 (ec73929_5836_1_815 B K H a p ec_h0 x) (ec73929_5836_1_798 B K H a p) (ec73929_5836_1_823 B K H a p ec_h0 Y q) (ec73929_5836_1_808 B K H a p ec_h0 (ec73929_5836_1_803 B K H a p ec_h0) (ec73929_5836_1_821 B K H a p ec_h0 Z q))) (@OAI.NumberTheory.ABC.Witt.Jet.{0, 0} p (ec73929_5836_1_797 B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ZMod p) (ZMod.commRing p) ec_h0 (ec73929_5836_1_815 B K H a p ec_h0 x) (ec73929_5836_1_798 B K H a p) (ec73929_5836_1_823 B K H a p ec_h0 Y q) (ec73929_5836_1_822 B K H a p ec_h0 Z q)) (@id.{0} (@Eq.{1} Prop (@OAI.NumberTheory.ABC.Witt.Jet.{0, 0} p (ec73929_5836_1_797 B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a)
    (ZMod p) (ZMod.commRing p) ec_h0 (ec73929_5836_1_815 B K H a p ec_h0 x) (ec73929_5836_1_798 B K H a p) (ec73929_5836_1_823 B K H a p ec_h0 Y q) (ec73929_5836_1_808 B K H a p ec_h0 (ec73929_5836_1_803 B K H a p ec_h0) (ec73929_5836_1_821 B K H a p ec_h0 Z q))) (@OAI.NumberTheory.ABC.Witt.Jet.{0, 0} p (ec73929_5836_1_797 B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ZMod p) (ZMod.commRing p) ec_h0 (ec73929_5836_1_815 B K H a p ec_h0 x) (ec73929_5836_1_798 B K H a p) (ec73929_5836_1_823 B K H a p ec_h0 Y q) (ec73929_5836_1_822 B K H a p ec_h0 Z q))) (@ec73929_5836_1_810 B K H a p ec_h0 (ec73929_5836_1_801 B K H a p ec_h0 (ec73929_5836_1_570 B K H a p ec_h0 (ec73929_5836_1_806 B K H a p ec_h0)) (ec73929_5836_1_801 B K H a p ec_h0 q (ec73929_5836_1_812 B K H a p ec_h0 Z))) (ec73929_5836_1_822 B K H a p ec_h0 Z q) (fun (_a : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_5836_1_797 B K H a) (ZMod p) (ec73929_5836_1_796 p ec_h0)) ↦ @OAI.NumberTheory.ABC.Witt.Jet.{0, 0} p (ec73929_5836_1_797 B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ZMod p) (ZMod.commRing p) ec_h0 (ec73929_5836_1_815 B K H a p ec_h0 x) (ec73929_5836_1_798 B K H a p) (ec73929_5836_1_823 B K H a p ec_h0 Y q) _a) (@mul_mul_mul_comm.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_5836_1_797 B K H a)
    (ZMod p) (ec73929_5836_1_796 p ec_h0)) (ec73929_5836_1_313 B K H a p ec_h0) (ec73929_5836_1_378 B K H a p) (ec73929_5836_1_806 B K H a p ec_h0) q (ec73929_5836_1_812 B K H a p ec_h0 Z)))) (@Eq.mpr.{0} (@OAI.NumberTheory.ABC.Witt.Jet.{0, 0} p (ec73929_5836_1_797 B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ZMod p) (ZMod.commRing p) ec_h0 (ec73929_5836_1_815 B K H a p ec_h0 x) (ec73929_5836_1_798 B K H a p) (ec73929_5836_1_823 B K H a p ec_h0 Y q) (ec73929_5836_1_822 B K H a p ec_h0 Z q)) (@OAI.NumberTheory.ABC.Witt.Jet.{0, 0} p (ec73929_5836_1_797 B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ZMod p) (ZMod.commRing p) ec_h0 (ec73929_5836_1_815 B K H a p ec_h0 x) (ec73929_5836_1_798 B K H a p) (ec73929_5836_1_823 B K H a p ec_h0 Y q) (ec73929_5836_1_816 B K H a p ec_h0 q (ec73929_5836_1_817 B K H a p ec_h0 Z))) (@id.{0} (@Eq.{1} Prop (@OAI.NumberTheory.ABC.Witt.Jet.{0, 0} p (ec73929_5836_1_797 B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ZMod p) (ZMod.commRing p) ec_h0 (ec73929_5836_1_815 B K H a p ec_h0 x) (ec73929_5836_1_798 B K H a p) (ec73929_5836_1_823 B K H a p ec_h0 Y q) (ec73929_5836_1_822 B K H a p ec_h0 Z q)) (@OAI.NumberTheory.ABC.Witt.Jet.{0, 0} p (ec73929_5836_1_797 B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ZMod p) (ZMod.commRing p) ec_h0 (ec73929_5836_1_815 B K H a p ec_h0 x) (ec73929_5836_1_798 B K H a p) (ec73929_5836_1_823 B K H a p ec_h0 Y q)
    (ec73929_5836_1_816 B K H a p ec_h0 q (ec73929_5836_1_817 B K H a p ec_h0 Z)))) (@ec73929_5836_1_810 B K H a p ec_h0 (ec73929_5836_1_814 B K H a p ec_h0 Z) (ec73929_5836_1_817 B K H a p ec_h0 Z) (fun (_a : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_5836_1_797 B K H a) (ZMod p) (ec73929_5836_1_796 p ec_h0)) ↦ @OAI.NumberTheory.ABC.Witt.Jet.{0, 0} p (ec73929_5836_1_797 B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ZMod p) (ZMod.commRing p) ec_h0 (ec73929_5836_1_815 B K H a p ec_h0 x) (ec73929_5836_1_798 B K H a p) (ec73929_5836_1_823 B K H a p ec_h0 Y q) (ec73929_5836_1_816 B K H a p ec_h0 q _a)) (@Eq.symm.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_5836_1_797 B K H a) (ZMod p) (ec73929_5836_1_796 p ec_h0)) (ec73929_5836_1_817 B K H a p ec_h0 Z) (ec73929_5836_1_814 B K H a p ec_h0 Z) (@map_mul.{0, 0, 0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_5836_1_797 B K H a) (ZMod p) (ec73929_5836_1_67 p)) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_5836_1_797 B K H a) (ZMod p) (ec73929_5836_1_796 p ec_h0)) (@AlgHom.{0, 0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a))
    (ec73929_5836_1_797 B K H a) (ZMod p) (ec73929_5836_1_796 p ec_h0)) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_5836_1_797 B K H a) (ZMod p) (ec73929_5836_1_796 p ec_h0)) (ec73929_5836_1_796 p ec_h0) (ec73929_5836_1_253 B K H a p ec_h0) (ec73929_5836_1_800 B K H a p ec_h0) (ec73929_5836_1_295 B K H a p ec_h0) (ec73929_5836_1_289 B K H a p ec_h0)) (ec73929_5836_1_247 B K H a p) (ec73929_5836_1_356 B K H a p ec_h0) (ec73929_5836_1_807 B K H a p ec_h0) (ec73929_5836_1_804 B K H a p ec_h0) (ec73929_5836_1_805 B K H a p ec_h0) (ec73929_5836_1_208 B K H a p) Z)))) (@OAI.NumberTheory.ABC.Witt.Jet.mul_left.{0, 0} p (ec73929_5836_1_797 B K H a) ec_h0 (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ZMod p) (ZMod.commRing p) (ec73929_5836_1_815 B K H a p ec_h0 x) (ec73929_5836_1_798 B K H a p) (ec73929_5836_1_818 B K H a p ec_h0 Y) (ec73929_5836_1_427 B K H a p ec_h0 (ec73929_5836_1_813 B K H a p ec_h0 Z)) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.jet_pull B K H a p ec_h0 x Y (ec73929_5836_1_813 B K H a p ec_h0 Z) (ec73929_5836_1_798 B K H a p) h) (ec73929_5836_1_819 B K H a p ec_h0 q))))))))))))

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
/-- Split a discrepancy summand after pulling it to the digit space. The
correction has bounded degree and vanishes at the target. On jets where `Y`
admits the smaller factor, the remainder admits the larger factor. -/
lemma term {x₀ : a.Axis → ℤ} (hx₀ : (x₀ none : ZMod p) ≠ 0)
    {M Y Z : R} (hM : Deg (wt p) (B * Q) M) (hY : Deg (wt p) (B * Q) Y)
    (hZ : Deg (wt p) (B * Q) Z)
    (hy : Deg (scaledWt p a.size) ((a.size (some a.d) - 1 / B) * Q) Y) :
    ∃ c d : S, DegreeEnergyBounds goalLow (B ^ 3) c ∧ DegreeEnergyBounds goalHigh (B ^ 3) d ∧
      waeval (center p a.s x₀) c = 0 ∧
      ∀ x : a.Axis → ℤ,
        Jet (center p a.s (a.decode x)) (Q / 2) Y (smallFac * Z) →
        Jet (center p a.s x) (Q / 2) (a.pull (M * Y) - c) (a.pull largeFac * d) := by
  exact (by rename_i ec_h0; exact (@ec73929_5836_1_225 B K H a p ec_h0 (fun (r : @OAI.NumberTheory.ABC.Witt.WP (Option (@Sigma (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0)) ↦ @Exists (@OAI.NumberTheory.ABC.Witt.WP (Option (@Sigma (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) (ec73929_5836_1_830 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0)) fun (q : @OAI.NumberTheory.ABC.Witt.WP (Option (@Sigma (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) (ec73929_5836_1_830 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0)) ↦ And (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_5836_1_831 B K H a) p (Option (@Sigma (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) (ec73929_5836_1_338 B K H a) (ec73929_5836_1_246 B) r) (And (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_5836_1_831 B K H a) p (Option (@Sigma (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) (ec73929_5836_1_260 B K) (ec73929_5836_1_246 B) q) (And (@Eq (ZMod p) (ec73929_5836_1_422 B K H a p ec_h0 x₀ r) (ec73929_5836_1_189 p ec_h0)) (@Eq (@OAI.NumberTheory.ABC.Witt.WP (Option (@Sigma (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) (ec73929_5836_1_831 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0)) (ec73929_5836_1_430 B K H a p ec_h0 M) (ec73929_5836_1_396 B K H a p ec_h0 r (ec73929_5836_1_419 B K H a p ec_h0 q)))))) (fun (x : @Exists (@OAI.NumberTheory.ABC.Witt.WP (Option (@Sigma (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0)) fun (r : @OAI.NumberTheory.ABC.Witt.WP (Option (@Sigma (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0)) ↦ @Exists (@OAI.NumberTheory.ABC.Witt.WP (Option (@Sigma (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0)) fun (q : @OAI.NumberTheory.ABC.Witt.WP (Option (@Sigma (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0)) ↦ And (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_5836_1_66 B K H a) p (Option (@Sigma (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) (ec73929_5836_1_338 B K H a) (ec73929_5836_1_246 B) r) (And (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_5836_1_66 B K H a) p (Option (@Sigma (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) (ec73929_5836_1_260 B K) (ec73929_5836_1_246 B) q) (And (@Eq (ZMod p) (ec73929_5836_1_422 B K H a p ec_h0 x₀ r) (ec73929_5836_1_189 p ec_h0)) (@Eq (@OAI.NumberTheory.ABC.Witt.WP (Option (@Sigma (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0)) (ec73929_5836_1_430 B K H a p ec_h0 M) (ec73929_5836_1_396 B K H a p ec_h0 r (ec73929_5836_1_419 B K H a p ec_h0 q)))))) ↦ @Exists (@OAI.NumberTheory.ABC.Witt.WP (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_5836_1_832 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0)) fun (c : @OAI.NumberTheory.ABC.Witt.WP (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_5836_1_832 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0)) ↦ @Exists (@OAI.NumberTheory.ABC.Witt.WP (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_5836_1_834 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0)) fun (d : @OAI.NumberTheory.ABC.Witt.WP (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_5836_1_834 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0)) ↦ And (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_5836_1_836 B K H a) p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_5836_1_257 B K H a) (ec73929_5836_1_163 B) c) (And (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_5836_1_836 B K H a) p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_5836_1_195 B K) (ec73929_5836_1_163 B) d) (And (@Eq (ZMod p) (ec73929_5836_1_405 B K H a p ec_h0 x₀ c) (ec73929_5836_1_189 p ec_h0)) (∀ (x : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int), @OAI.NumberTheory.ABC.Witt.Jet p (ec73929_5836_1_836 B K H a) (Option (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ZMod p) (ZMod.commRing p) ec_h0 (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.center (Option (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p (ec73929_5836_1_836 B K H a) ec_h0 (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.decode B K H a x)) (ec73929_5836_1_837 B K H a p) Y (ec73929_5836_1_369 B K H a p ec_h0 Z) → @OAI.NumberTheory.ABC.Witt.Jet p (ec73929_5836_1_836 B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ZMod p) (ZMod.commRing p) ec_h0 (ec73929_5836_1_131 B K H a p ec_h0 x) (ec73929_5836_1_837 B K H a p) (ec73929_5836_1_445 B K H a p ec_h0 M Y c) (ec73929_5836_1_446 B K H a p ec_h0 d))))) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds.split (ec73929_5836_1_66 B K H a) p (@Sigma (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i)) (ec73929_5836_1_260 B K) (ec73929_5836_1_246 B) (ec73929_5836_1_75 B K H a) ec_h0 (ec73929_5836_1_430 B K H a p ec_h0 M) (@ec73929_5836_1_96 B K H a p ec_h0 g M hM) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.cost_away B K H a p ec_h0 g M hM) (@ec73929_5836_1_114 (ec73929_5836_1_260 B K) (@ec73929_5836_1_223 (ec73929_5836_1_195 B K) ec73929_5836_1_165 (@mul_pos Real ec73929_5836_1_47 (ec73929_5836_1_163 B) K ec73929_5836_1_46 ec73929_5836_1_69 (ec73929_5836_1_199 B K H g) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale.Kpos B K H g)) ec73929_5836_1_302)) (@ec73929_5836_1_114 (ec73929_5836_1_246 B) (@ec73929_5836_1_223 (ec73929_5836_1_163 B) ec73929_5836_1_165 (ec73929_5836_1_199 B K H g) ec73929_5836_1_302)) (ec73929_5836_1_68 B K H a) x₀ hx₀) (ec73929_5836_1_829 B K H a p ec_h0 g x₀ M Y Z hY hZ hy)))

/-! ## Correcting -/

omit g [Fact p.Prime] in
theorem ec73929_6895_1_951 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) {a₁ a₂ : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p)} (f : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) → Prop), @Eq.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p)) a₁ a₂ → @Eq.{1} Prop (f a₁) (f a₂) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ @ec73929_6895_1_859 B K H a p

omit g [Fact p.Prime] in
theorem ec73929_6895_1_953 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) {D E D' E' : Real} {f : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))}, @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_6895_1_39 B K H a) p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) D E f → @LE.le.{0} Real Real.instLE D D' → @LE.le.{0} Real Real.instLE E E' → @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_6895_1_39 B K H a) p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) D' E' f :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ @ec73929_6895_1_849 B K H a p

omit g [Fact p.Prime] in
theorem ec73929_6895_1_958 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) {D E : Real} {f : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))}, @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_6895_1_39 B K H a) p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) D E f → @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p)) (@OAI.NumberTheory.ABC.Witt.energy.{0} (ec73929_6895_1_39 B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) p) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) E (@Nat.cast.{0} Real Real.instNatCast (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.lastWeight p (ec73929_6895_1_39 B K H a)))) f :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ @ec73929_6895_1_847 B K H a p

omit g [Fact p.Prime] in
theorem ec73929_6895_1_963 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) {D E : Real} {α : Type} (inst : Fintype.{0} α) {F : α → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))}, (∀ (i : α), @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_6895_1_39 B K H a) p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) D E (F i)) → @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_6895_1_39 B K H a) p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) D E (@Finset.sum.{0, 0} α (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@AddMonoidAlgebra.instAddCommMonoid.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p)))) (@Finset.univ.{0} α inst) fun (i : α) ↦ F i) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ @ec73929_6895_1_862 B K H a p

omit g [Fact p.Prime] in
theorem ec73929_6895_1_965 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) {D E : Real} {f : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))}, @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_6895_1_39 B K H a) p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) D E f → @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p)) (@OAI.NumberTheory.ABC.Witt.wt.{0} (ec73929_6895_1_39 B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) p) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) D (@Nat.cast.{0} Real Real.instNatCast (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.lastWeight p (ec73929_6895_1_39 B K H a)))) f :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ @ec73929_6895_1_854 B K H a p

omit g [Fact p.Prime] in
theorem ec73929_6895_1_968 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) {p_1 : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → Prop} (w : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)), p_1 w → @Exists.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) p_1 :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ @ec73929_6895_1_872 B K H a p ec_h0

omit g [Fact p.Prime] in
theorem ec73929_6895_1_997 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) {p_1 : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → Prop} (h : @Exists.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) fun (x : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) ↦ p_1 x), p_1 (@Classical.choose.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) p_1 h) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ @ec73929_6895_1_898 B K H a p ec_h0

omit g [Fact p.Prime] in
theorem ec73929_6895_1_1052 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) {D E : Real} {α : Type} (inst : Fintype.{0} α) {F : α → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))}, (∀ (i : α), @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_6895_1_39 B K H a) p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) D E (F i)) → @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_6895_1_39 B K H a) p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) D E (@Finset.sum.{0, 0} α (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@AddMonoidAlgebra.instAddCommMonoid.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p)))) (@Finset.univ.{0} α inst) fun (i : α) ↦ F i) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ @ec73929_6895_1_963 B K H a p

omit g [Fact p.Prime] in
theorem ec73929_6895_1_1053 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) {D E D' E' : Real} {f : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))}, @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_6895_1_39 B K H a) p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) D E f → @LE.le.{0} Real Real.instLE D D' → @LE.le.{0} Real Real.instLE E E' → @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_6895_1_39 B K H a) p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) D' E' f :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ @ec73929_6895_1_953 B K H a p

omit g [Fact p.Prime] in
theorem ec73929_6895_1_1061 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) {D E : Real} {f : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))}, @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_6895_1_39 B K H a) p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) D E f → @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p)) (@OAI.NumberTheory.ABC.Witt.wt.{0} (ec73929_6895_1_39 B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) p) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) D (@Nat.cast.{0} Real Real.instNatCast (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.lastWeight p (ec73929_6895_1_39 B K H a)))) f :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ @ec73929_6895_1_965 B K H a p

omit g [Fact p.Prime] in
theorem ec73929_6895_1_1068 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) {D E : Real} {f : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))}, @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_6895_1_39 B K H a) p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) D E f → @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p)) (@OAI.NumberTheory.ABC.Witt.energy.{0} (ec73929_6895_1_39 B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) p) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) E (@Nat.cast.{0} Real Real.instNatCast (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.lastWeight p (ec73929_6895_1_39 B K H a)))) f :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ @ec73929_6895_1_958 B K H a p

omit g [Fact p.Prime] in
theorem ec73929_6895_1_1087 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) {p_1 : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → Prop} (h : @Exists.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) fun (x : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) ↦ p_1 x), p_1 (@Classical.choose.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) p_1 h) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ @ec73929_6895_1_997 B K H a p ec_h0

omit g [Fact p.Prime] in
theorem ec73929_6895_1_1155 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) {D E D' E' : Real} {f : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))}, @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_6895_1_39 B K H a) p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) D E f → @LE.le.{0} Real Real.instLE D D' → @LE.le.{0} Real Real.instLE E E' → @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_6895_1_39 B K H a) p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) D' E' f :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ @ec73929_6895_1_1053 B K H a p

omit g [Fact p.Prime] in
theorem ec73929_6895_1_1157 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) {D E : Real} {f : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))}, @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_6895_1_39 B K H a) p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) D E f → @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p)) (@OAI.NumberTheory.ABC.Witt.energy.{0} (ec73929_6895_1_39 B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) p) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) E (@Nat.cast.{0} Real Real.instNatCast (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.lastWeight p (ec73929_6895_1_39 B K H a)))) f :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ @ec73929_6895_1_1068 B K H a p

omit g [Fact p.Prime] in
theorem ec73929_6895_1_1159 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) {D E : Real} {f : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))}, @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_6895_1_39 B K H a) p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) D E f → @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p)) (@OAI.NumberTheory.ABC.Witt.wt.{0} (ec73929_6895_1_39 B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) p) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) D (@Nat.cast.{0} Real Real.instNatCast (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.lastWeight p (ec73929_6895_1_39 B K H a)))) f :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ @ec73929_6895_1_1061 B K H a p

omit g [Fact p.Prime] in
theorem ec73929_6895_1_1163 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) {D E : Real} {α : Type} (inst : Fintype.{0} α) {F : α → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))}, (∀ (i : α), @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_6895_1_39 B K H a) p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) D E (F i)) → @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_6895_1_39 B K H a) p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) D E (@Finset.sum.{0, 0} α (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@AddMonoidAlgebra.instAddCommMonoid.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p)))) (@Finset.univ.{0} α inst) fun (i : α) ↦ F i) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ @ec73929_6895_1_1052 B K H a p

omit g [Fact p.Prime] in
theorem ec73929_6895_1_1193 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) {p_1 : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → Prop} (h : @Exists.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) fun (x : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) ↦ p_1 x), p_1 (@Classical.choose.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) p_1 h) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ @ec73929_6895_1_1087 B K H a p ec_h0

omit g [Fact p.Prime] in
theorem ec73929_6895_1_1263 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) {D E D' E' : Real} {f : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))}, @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_6895_1_39 B K H a) p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) D E f → @LE.le.{0} Real Real.instLE D D' → @LE.le.{0} Real Real.instLE E E' → @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_6895_1_39 B K H a) p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) D' E' f :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ @ec73929_6895_1_1155 B K H a p

omit g [Fact p.Prime] in
theorem ec73929_6895_1_1267 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) {D E : Real} {α : Type} (inst : Fintype.{0} α) {F : α → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))}, (∀ (i : α), @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_6895_1_39 B K H a) p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) D E (F i)) → @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_6895_1_39 B K H a) p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) D E (@Finset.sum.{0, 0} α (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@AddMonoidAlgebra.instAddCommMonoid.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p)))) (@Finset.univ.{0} α inst) fun (i : α) ↦ F i) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ @ec73929_6895_1_1163 B K H a p

omit g [Fact p.Prime] in
theorem ec73929_6895_1_1270 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) {D E : Real} {f : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))}, @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_6895_1_39 B K H a) p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) D E f → @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p)) (@OAI.NumberTheory.ABC.Witt.wt.{0} (ec73929_6895_1_39 B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) p) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) D (@Nat.cast.{0} Real Real.instNatCast (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.lastWeight p (ec73929_6895_1_39 B K H a)))) f :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ @ec73929_6895_1_1159 B K H a p

omit g [Fact p.Prime] in
theorem ec73929_6895_1_1272 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) {D E : Real} {f : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))}, @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_6895_1_39 B K H a) p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) D E f → @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p)) (@OAI.NumberTheory.ABC.Witt.energy.{0} (ec73929_6895_1_39 B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) p) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) E (@Nat.cast.{0} Real Real.instNatCast (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.lastWeight p (ec73929_6895_1_39 B K H a)))) f :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ @ec73929_6895_1_1157 B K H a p

omit g [Fact p.Prime] in
theorem ec73929_6895_1_1312 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) {p_1 : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → Prop} (h : @Exists.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) fun (x : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) ↦ p_1 x), p_1 (@Classical.choose.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) p_1 h) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ @ec73929_6895_1_1193 B K H a p ec_h0

end Augmented

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_ShortRows
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Augmenting the seed label with short rows

Use all monomials up to the elimination degree bound to index the rows.
Adjoin the digit base `θ` and all row entries to the seed label. Each
monomial value is multiplied by the seed's auxiliary factor `b`, and
the congruences use the modulus `θ^L * d`.

We construct a target and small lifts satisfying these equations. The
bounds on row length give a degree saving relative to `θ^L * d` even
when `b` is large.
-/

noncomputable section
namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation

open Real (exp log)
open Fintype (card)
open OAI.NumberTheory.Transcendence.PolyAction

/-! ## Setting -/

variable {A D κ H c B K : ℝ} (S : SeedData A D κ H c)

variable (g : Setup A D κ H c B K)

/-! ## Monomial estimates -/

include g

/-! ## Target -/

omit g in
theorem ec27162_8072_1_5409 :
    ∀ (B T : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 484) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 484) ec27162_8072_1_547 (ec27162_8072_1_4246 B T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 484) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 484) ec27162_8072_1_547 (ec27162_8072_1_4246 B T)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_547 d) :=
  fun (B T : Real) ↦ ec27162_8072_1_5174 B T

omit g in
theorem ec27162_8072_1_5415 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3084) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3084) ec27162_8072_1_548 (ec27162_8072_1_1847 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3084) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3084) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3084) ec27162_8072_1_548 (ec27162_8072_1_1847 H K)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_548 d) :=
  fun (H K : Real) ↦ ec27162_8072_1_5035 H K

omit g in
theorem ec27162_8072_1_5419 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 45035996273704972) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45035996273704972) ec27162_8072_1_219 (ec27162_8072_1_1311 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45035996273704972) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 45035996273704972) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45035996273704972) ec27162_8072_1_219 (ec27162_8072_1_1311 H K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_219 d) :=
  fun (H K : Real) ↦ ec27162_8072_1_5010 H K

omit g in
theorem ec27162_8072_1_5425 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18114612) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18114612) ec27162_8072_1_368 (ec27162_8072_1_1748 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18114612) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18114612) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18114612) ec27162_8072_1_368 (ec27162_8072_1_1748 H K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_368 d) :=
  fun (H K : Real) ↦ ec27162_8072_1_5038 H K

omit g in
theorem ec27162_8072_1_5426 :
    ∀ (H B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22356520) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22356520) ec27162_8072_1_452 (ec27162_8072_1_2115 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22356520) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22356520) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22356520) ec27162_8072_1_452 (ec27162_8072_1_2115 H B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_452 d) :=
  fun (H B : Real) ↦ ec27162_8072_1_5058 H B

omit g in
theorem ec27162_8072_1_5434 :
    ∀ (H B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1962504) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1962504) ec27162_8072_1_471 (ec27162_8072_1_1755 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1962504) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1962504) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1962504) ec27162_8072_1_471 (ec27162_8072_1_1755 H B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_471 d) :=
  fun (H B : Real) ↦ ec27162_8072_1_5062 H B

omit g in
theorem ec27162_8072_1_5436 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12968) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12968) ec27162_8072_1_516 (ec27162_8072_1_2175 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12968) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12968) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12968) ec27162_8072_1_516 (ec27162_8072_1_2175 H K)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_516 d) :=
  fun (H K : Real) ↦ ec27162_8072_1_5163 H K

omit g in
theorem ec27162_8072_1_5442 :
    ∀ (H K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45035996273704972) ec27162_8072_1_219 (ec27162_8072_1_1311 H K)) ec27162_8072_1_276 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_219 (nat_lit 1)) :=
  fun (H K : Real) ↦ ec27162_8072_1_5033 H K

omit g in
theorem ec27162_8072_1_5456 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14724) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14724) ec27162_8072_1_485 (ec27162_8072_1_1852 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14724) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14724) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14724) ec27162_8072_1_485 (ec27162_8072_1_1852 H K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_485 d) :=
  fun (H K : Real) ↦ ec27162_8072_1_5148 H K

omit g in
theorem ec27162_8072_1_5458 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14724) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14724) ec27162_8072_1_485 (ec27162_8072_1_1852 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14724) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14724) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14724) ec27162_8072_1_485 (ec27162_8072_1_1852 H K)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_485 d) :=
  fun (H K : Real) ↦ ec27162_8072_1_5021 H K

omit g in
theorem ec27162_8072_1_5460 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3084) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3084) ec27162_8072_1_548 (ec27162_8072_1_1847 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3084) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3084) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3084) ec27162_8072_1_548 (ec27162_8072_1_1847 H K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_548 d) :=
  fun (H K : Real) ↦ ec27162_8072_1_5083 H K

omit g in
theorem ec27162_8072_1_5467 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18114572) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18114572) ec27162_8072_1_186 (ec27162_8072_1_1307 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18114572) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18114572) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18114572) ec27162_8072_1_186 (ec27162_8072_1_1307 H K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_186 d) :=
  fun (H K : Real) ↦ ec27162_8072_1_5069 H K

omit g in
theorem ec27162_8072_1_5469 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 33924) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 33924) ec27162_8072_1_536 (ec27162_8072_1_2174 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 33924) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 33924) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 33924) ec27162_8072_1_536 (ec27162_8072_1_2174 H K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_536 d) :=
  fun (H K : Real) ↦ ec27162_8072_1_4994 H K

omit g in
theorem ec27162_8072_1_5497 :
    ∀ (H c B T : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4255844) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4255844) ec27162_8072_1_1520 (ec27162_8072_1_4269 H c B T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4255844) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4255844) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4255844) ec27162_8072_1_1520 (ec27162_8072_1_4269 H c B T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_1520 d) :=
  fun (H c B T : Real) ↦ ec27162_8072_1_5203 H c B T

omit g in
theorem ec27162_8072_1_5507 :
    ∀ (H B K : Real) (θ : Int) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 562949953421314000000003600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 562949953421314000000003600) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 562949953421314000000003600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 562949953421314000000003600) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 562949953421314000000003600) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_1228 d) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_5196 H B K θ

omit g in
theorem ec27162_8072_1_5513 :
    ∀ (H B K : Real) (θ : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 562949953421314000000003600) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ)) ec27162_8072_1_276 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_1228 ec27162_8072_1_52) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_5191 H B K θ

omit g in
theorem ec27162_8072_1_5520 :
    ∀ (H B K : Real) (θ : Int) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 562949953421314000000003600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 562949953421314000000003600) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 562949953421314000000003600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 562949953421314000000003600) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 562949953421314000000003600) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_1228 d) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_5199 H B K θ

omit g in
theorem ec27162_8072_1_5536 :
    ∀ (H c B T : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4255844) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4255844) ec27162_8072_1_1520 (ec27162_8072_1_4269 H c B T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4255844) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4255844) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4255844) ec27162_8072_1_1520 (ec27162_8072_1_4269 H c B T)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_1520 d) :=
  fun (H c B T : Real) ↦ ec27162_8072_1_5222 H c B T

omit g in
theorem ec27162_8072_1_5537 :
    ∀ (H B K : Real) (θ : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 562949953421314000000003600) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ)) (ec27162_8072_1_3543 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_1228 (nat_lit 1)) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_5211 H B K θ

omit g in
theorem ec27162_8072_1_5580 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (T : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 170393600068157400646144396) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 170393600068157400646144396) ec27162_8072_1_1697 (ec27162_8072_1_4300 A D κ H c B K S T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170393600068157400646144396) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 170393600068157400646144396) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 170393600068157400646144396) ec27162_8072_1_1697 (ec27162_8072_1_4300 A D κ H c B K S T)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_1697 d) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (T : Real) ↦ ec27162_8072_1_5296 A D κ H c B K S T

omit g in
theorem ec27162_8072_1_5581 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (T x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_4304 A D κ H c B K S T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_4304 A D κ H c B K S T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (T : Real) ↦ ec27162_8072_1_5278 A D κ H c B K S T

omit g in
theorem ec27162_8072_1_5582 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 170393600068157400646144396) ec27162_8072_1_1697 (ec27162_8072_1_4300 A D κ H c B K S T) ec27162_8072_1_1370 (ec27162_8072_1_4266 A D κ H c B K S T) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (T : Real) ↦ ec27162_8072_1_5288 A D κ H c B K S T

omit g in
theorem ec27162_8072_1_5583 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (T : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_4304 A D κ H c B K S T) ec27162_8072_1_276 ec27162_8072_1_1758 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_4304 A D κ H c B K S T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec27162_8072_1_276) (Nat.mul n ec27162_8072_1_1758) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (T : Real) ↦ ec27162_8072_1_5282 A D κ H c B K S T

omit g in
theorem ec27162_8072_1_5585 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (T x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_4304 A D κ H c B K S T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_4304 A D κ H c B K S T) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_4304 A D κ H c B K S T) (Nat.add k l) Bool.true :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (T : Real) ↦ ec27162_8072_1_5289 A D κ H c B K S T

omit g in
theorem ec27162_8072_1_5586 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (T x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_4304 A D κ H c B K S T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_4304 A D κ H c B K S T) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_4304 A D κ H c B K S T) (Nat.add k l) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (T : Real) ↦ ec27162_8072_1_5294 A D κ H c B K S T

omit g in
theorem ec27162_8072_1_5587 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 170393600068157400646144396) ec27162_8072_1_1697 (ec27162_8072_1_4300 A D κ H c B K S T) ec27162_8072_1_1697 (ec27162_8072_1_4300 A D κ H c B K S T) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (T : Real) ↦ ec27162_8072_1_5280 A D κ H c B K S T

omit g in
theorem ec27162_8072_1_5588 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (T x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_4304 A D κ H c B K S T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_4304 A D κ H c B K S T) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_4304 A D κ H c B K S T) (Nat.add k l) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (T : Real) ↦ ec27162_8072_1_5277 A D κ H c B K S T

omit g in
theorem ec27162_8072_1_5589 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 170393600068157400646144396) ec27162_8072_1_1697 (ec27162_8072_1_4300 A D κ H c B K S T) ec27162_8072_1_1423 (ec27162_8072_1_4287 A D κ H c B K S T) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (T : Real) ↦ ec27162_8072_1_5281 A D κ H c B K S T

omit g in
theorem ec27162_8072_1_5590 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 170393600068157400646144396) ec27162_8072_1_1697 (ec27162_8072_1_4300 A D κ H c B K S T) ec27162_8072_1_183 (ec27162_8072_1_1152 B) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (T : Real) ↦ ec27162_8072_1_5285 A D κ H c B K S T

omit g in
theorem ec27162_8072_1_5592 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 170393600068157400646144396) ec27162_8072_1_1697 (ec27162_8072_1_4300 A D κ H c B K S T)) (ec27162_8072_1_4053 H T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_1697 ec27162_8072_1_1287) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (T : Real) ↦ ec27162_8072_1_5295 A D κ H c B K S T

omit g in
theorem ec27162_8072_1_5593 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (T : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_4304 A D κ H c B K S T) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_4304 A D κ H c B K S T) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_4304 A D κ H c B K S T) (Nat.add k l) (Bool.or s t) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (T : Real) ↦ ec27162_8072_1_5283 A D κ H c B K S T

omit g in
theorem ec27162_8072_1_5594 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 170393600068157400646144396) ec27162_8072_1_1697 (ec27162_8072_1_4300 A D κ H c B K S T) ec27162_8072_1_1518 (ec27162_8072_1_4292 A D κ H c B K S T) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (T : Real) ↦ ec27162_8072_1_5274 A D κ H c B K S T

omit g in
theorem ec27162_8072_1_5595 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (T x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_4304 A D κ H c B K S T) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_4304 A D κ H c B K S T) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_4304 A D κ H c B K S T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (T : Real) ↦ ec27162_8072_1_5276 A D κ H c B K S T

omit g in
theorem ec27162_8072_1_5614 :
    ∀ (H K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45035996273704972) ec27162_8072_1_219 (ec27162_8072_1_1311 H K)) ec27162_8072_1_276 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_219 (nat_lit 1)) :=
  fun (H K : Real) ↦ ec27162_8072_1_5442 H K

/-! ## Lift -/

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation
end
end


