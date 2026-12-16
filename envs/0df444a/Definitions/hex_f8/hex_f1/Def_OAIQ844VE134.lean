-- Prove2me | Definitions.hex_f8.hex_f1.Def_OAIQ844VE134
-- name    : OAIQ844VE134
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T17:34:50.778212+00:00
-- url     : https://prove2.me/theorems/f8f13d5b-e2b8-57e1-808d-e0ba26afe74c
-- title:
--   Definitions bundle OAIQ844VE134 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 723 declarations of OpenAI's Lean: 451 definitions and 272 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_8529_1_100`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_8529_1_101`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_8529_1_117`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_8529_1_122`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_8529_1_123`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_8529_1_125`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_8529_1_129`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_8529_1_130`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_8529_1_131`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_8529_1_132`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_8529_1_133`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_8529_1_134`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_8529_1_135`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_8529_1_141`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_8529_1_142`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_8529_1_143`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_8529_1_145`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_8529_1_150`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_8529_1_153`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_8529_1_154`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_8529_1_155`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_8529_1_162`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_8529_1_163`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_8529_1_165`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_8529_1_166`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_8529_1_167`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_8529_1_168`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_8529_1_170`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_8529_1_172`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_8529_1_173`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_8529_1_175`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_8529_1_176`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_8529_1_177`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_8529_1_178`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_8529_1_181`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_8529_1_182`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_8529_1_183`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_8529_1_186`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_8529_1_187`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_8529_1_189` and 411 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_TargetDigits`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/TargetDigits.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE053` and `OAIQ844VE117` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE152`, `OAIQ844VE153` and `OAIQ844VE154`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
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
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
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
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_46.hex_2c.Def_OAIQ844VE053
import Definitions.hex_67.hex_bd.Def_OAIQ844VE117

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_TargetDigits
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Signed digits for the target

The digit base `θ` is itself a coordinate. We record degree bounds both
including and excluding this coordinate. Adjusting the units digit gives
exact equality on lifts.

The signed representation adapts `OAI.NumberTheory.ABC.Rational.ProbesDigits`
and uses the decoding and degree estimates of the bounded-degree Jacobian argument.
-/

noncomputable section
namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing

open OAI.NumberTheory.ABC.Witt MvPolynomial OAI.NumberTheory.ABC.Rational.Probes
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm
open Real (exp log)

namespace Augmented

variable {B K H : ℝ} (a : Augmented B K H)

/-! ## Bounds -/

variable (g : Scale B K H)
include g

lemma norm_code (i) : ‖a.code i‖ ≤ K * B + 1 := by
  cases i with
  | none =>
    rw [code, Option.elim_none, norm_X]
    exact le_add_of_nonneg_left (mul_nonneg g.Kpos.le g.Bpos.le)
  | some i => exact (Digits.norm_le ..).trans (a.len_le' g i)

/-! ## Target -/

/-! ## Lift -/

omit g in
@[reducible] noncomputable def ec48127_8529_1_86 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_8529_1_56

omit g in
@[reducible] noncomputable def ec48127_8529_1_87 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_8529_1_48

omit g in
@[reducible] noncomputable def ec48127_8529_1_88 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_8529_1_50

omit g in
@[reducible] noncomputable def ec48127_8529_1_92 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_8529_1_48

omit g in
@[reducible] noncomputable def ec48127_8529_1_95 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_8529_1_56

omit g in
@[reducible] noncomputable def ec48127_8529_1_98 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_8529_1_50

omit g in
@[reducible] noncomputable def ec48127_8529_1_100 :
    Nat :=
  ec48127_8529_1_88 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_8529_1_101 :
    Nat :=
  ec48127_8529_1_98 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_8529_1_117 :
    Nat :=
  ec48127_8529_1_87 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_8529_1_122 :
    Nat :=
  ec48127_8529_1_86 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_8529_1_123 :
    Nat :=
  ec48127_8529_1_95 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_8529_1_125 :
    Nat :=
  ec48127_8529_1_92 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_8529_1_129 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_8529_1_109

omit g in
@[reducible] noncomputable def ec48127_8529_1_130 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_8529_1_120

omit g in
@[reducible] noncomputable def ec48127_8529_1_131 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_8529_1_126

omit g in
@[reducible] noncomputable def ec48127_8529_1_132 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_8529_1_116

omit g in
@[reducible] noncomputable def ec48127_8529_1_133 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_8529_1_126

omit g in
@[reducible] noncomputable def ec48127_8529_1_134 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_8529_1_99

omit g in
@[reducible] noncomputable def ec48127_8529_1_135 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_8529_1_99

omit g in
@[reducible] noncomputable def ec48127_8529_1_141 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_8529_1_109

omit g in
@[reducible] noncomputable def ec48127_8529_1_142 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_8529_1_116

omit g in
@[reducible] noncomputable def ec48127_8529_1_143 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_8529_1_110

omit g in
@[reducible] noncomputable def ec48127_8529_1_145 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_8529_1_110

omit g in
@[reducible] noncomputable def ec48127_8529_1_150 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_8529_1_127

omit g in
@[reducible] noncomputable def ec48127_8529_1_153 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_8529_1_115

omit g in
@[reducible] noncomputable def ec48127_8529_1_154 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_8529_1_127

omit g in
@[reducible] noncomputable def ec48127_8529_1_155 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_8529_1_120

omit g in
theorem ec48127_8529_1_160 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec48127_8529_1_109) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec48127_8529_1_109 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec48127_8529_1_109 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 25508) ec48127_8529_1_109

omit g in
@[reducible] noncomputable def ec48127_8529_1_162 :
    Nat :=
  Nat.mul (nat_lit 1954305) ec48127_8529_1_125

omit g in
@[reducible] noncomputable def ec48127_8529_1_163 :
    Nat :=
  ec48127_8529_1_87 ec48127_8529_1_22

omit g in
@[reducible] noncomputable def ec48127_8529_1_165 :
    Nat :=
  ec48127_8529_1_134 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_8529_1_166 :
    Nat :=
  ec48127_8529_1_153 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_8529_1_167 :
    Nat :=
  ec48127_8529_1_130 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_8529_1_168 :
    Nat :=
  Nat.mul (nat_lit 69) ec48127_8529_1_101

omit g in
@[reducible] noncomputable def ec48127_8529_1_170 :
    Nat :=
  Nat.add (nat_lit 0) ec48127_8529_1_123

omit g in
@[reducible] noncomputable def ec48127_8529_1_172 :
    Nat :=
  ec48127_8529_1_143 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_8529_1_173 :
    Nat :=
  ec48127_8529_1_95 ec48127_8529_1_0

omit g in
@[reducible] noncomputable def ec48127_8529_1_175 :
    Nat :=
  ec48127_8529_1_155 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_8529_1_176 :
    Nat :=
  Nat.mul (nat_lit 1954304) ec48127_8529_1_122

omit g in
@[reducible] noncomputable def ec48127_8529_1_177 :
    Nat :=
  ec48127_8529_1_88 ec48127_8529_1_23

omit g in
@[reducible] noncomputable def ec48127_8529_1_178 :
    Nat :=
  ec48127_8529_1_150 (nat_lit 1)

omit g in
theorem ec48127_8529_1_180 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec48127_8529_1_109) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec48127_8529_1_109 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec48127_8529_1_109 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_8529_1_109 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 25508) ec48127_8529_1_109

omit g in
@[reducible] noncomputable def ec48127_8529_1_181 :
    Nat :=
  Nat.add (nat_lit 0) ec48127_8529_1_117

omit g in
@[reducible] noncomputable def ec48127_8529_1_182 :
    Nat :=
  ec48127_8529_1_132 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_8529_1_183 :
    Nat :=
  ec48127_8529_1_135 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_8529_1_186 :
    Nat :=
  ec48127_8529_1_141 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_8529_1_187 :
    Nat :=
  ec48127_8529_1_154 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_8529_1_189 :
    Nat :=
  Nat.add (nat_lit 0) ec48127_8529_1_100

omit g in
theorem ec48127_8529_1_190 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec48127_8529_1_109), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec48127_8529_1_109 s ec48127_8529_1_109 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 25508) ec48127_8529_1_109

omit g in
@[reducible] noncomputable def ec48127_8529_1_193 :
    Nat :=
  ec48127_8529_1_142 (nat_lit 1)

omit g in
theorem ec48127_8529_1_194 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec48127_8529_1_109) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec48127_8529_1_109 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec48127_8529_1_109 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_8529_1_109 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 25508) ec48127_8529_1_109

omit g in
@[reducible] noncomputable def ec48127_8529_1_195 :
    Nat :=
  ec48127_8529_1_133 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_8529_1_197 :
    Nat :=
  ec48127_8529_1_145 (nat_lit 1)

omit g in
theorem ec48127_8529_1_201 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec48127_8529_1_109) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec48127_8529_1_109 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec48127_8529_1_109 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 25508) ec48127_8529_1_109 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec48127_8529_1_109 slots) k Bool.true → @LT.lt.{0} Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 25508) ec48127_8529_1_109

omit g in
@[reducible] noncomputable def ec48127_8529_1_202 :
    Nat :=
  ec48127_8529_1_131 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_8529_1_204 :
    Nat :=
  ec48127_8529_1_129 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_8529_1_205 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_8529_1_161

omit g in
@[reducible] noncomputable def ec48127_8529_1_208 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_8529_1_161

omit g in
@[reducible] noncomputable def ec48127_8529_1_209 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_8529_1_174

omit g in
@[reducible] noncomputable def ec48127_8529_1_214 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_8529_1_174

omit g in
@[reducible] noncomputable def ec48127_8529_1_221 :
    Nat :=
  ec48127_8529_1_131 ec48127_8529_1_25

omit g in
@[reducible] noncomputable def ec48127_8529_1_222 :
    Nat :=
  ec48127_8529_1_150 ec48127_8529_1_18

omit g in
@[reducible] noncomputable def ec48127_8529_1_223 :
    Nat :=
  ec48127_8529_1_141 ec48127_8529_1_9

omit g in
@[reducible] noncomputable def ec48127_8529_1_224 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec48127_8529_1_172

omit g in
@[reducible] noncomputable def ec48127_8529_1_228 :
    Nat :=
  ec48127_8529_1_134 ec48127_8529_1_29

omit g in
@[reducible] noncomputable def ec48127_8529_1_230 :
    Nat :=
  ec48127_8529_1_145 ec48127_8529_1_37

omit g in
@[reducible] noncomputable def ec48127_8529_1_231 :
    Nat :=
  ec48127_8529_1_135 ec48127_8529_1_29

omit g in
@[reducible] noncomputable def ec48127_8529_1_236 :
    Nat :=
  ec48127_8529_1_130 ec48127_8529_1_36

omit g in
@[reducible] noncomputable def ec48127_8529_1_238 :
    Nat :=
  ec48127_8529_1_214 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_8529_1_240 :
    Nat :=
  ec48127_8529_1_154 ec48127_8529_1_18

omit g in
@[reducible] noncomputable def ec48127_8529_1_243 :
    Nat :=
  Nat.mul (nat_lit 100) ec48127_8529_1_177

omit g in
@[reducible] noncomputable def ec48127_8529_1_247 :
    Nat :=
  Nat.mul (nat_lit 69) ec48127_8529_1_183

omit g in
@[reducible] noncomputable def ec48127_8529_1_251 :
    Nat :=
  Nat.mul (nat_lit 20493) ec48127_8529_1_175

omit g in
@[reducible] noncomputable def ec48127_8529_1_253 :
    Nat :=
  Nat.mul (nat_lit 69) ec48127_8529_1_178

omit g in
@[reducible] noncomputable def ec48127_8529_1_257 :
    Nat :=
  ec48127_8529_1_209 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_8529_1_259 :
    Nat :=
  ec48127_8529_1_129 ec48127_8529_1_9

omit g in
@[reducible] noncomputable def ec48127_8529_1_260 :
    Nat :=
  ec48127_8529_1_205 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_8529_1_261 :
    Nat :=
  ec48127_8529_1_153 ec48127_8529_1_38

omit g in
@[reducible] noncomputable def ec48127_8529_1_263 :
    Nat :=
  Nat.mul (nat_lit 5865) ec48127_8529_1_186

omit g in
@[reducible] noncomputable def ec48127_8529_1_265 :
    Nat :=
  ec48127_8529_1_143 ec48127_8529_1_37

omit g in
@[reducible] noncomputable def ec48127_8529_1_266 :
    Nat :=
  ec48127_8529_1_142 ec48127_8529_1_16

omit g in
@[reducible] noncomputable def ec48127_8529_1_268 :
    Nat :=
  Nat.mul (nat_lit 1954304) ec48127_8529_1_182

omit g in
@[reducible] noncomputable def ec48127_8529_1_272 :
    Nat :=
  Nat.mul (nat_lit 5865) ec48127_8529_1_204

omit g in
@[reducible] noncomputable def ec48127_8529_1_273 :
    Nat :=
  Nat.mul (nat_lit 5865) ec48127_8529_1_197

omit g in
@[reducible] noncomputable def ec48127_8529_1_274 :
    Nat :=
  ec48127_8529_1_208 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_8529_1_275 :
    Nat :=
  ec48127_8529_1_155 ec48127_8529_1_36

omit g in
@[reducible] noncomputable def ec48127_8529_1_284 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1954302)) ec48127_8529_1_170

omit g in
@[reducible] noncomputable def ec48127_8529_1_285 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 905728)) ec48127_8529_1_181

omit g in
@[reducible] noncomputable def ec48127_8529_1_288 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 68)) ec48127_8529_1_189

omit g in
@[reducible] noncomputable def ec48127_8529_1_290 :
    Nat :=
  Nat.mul (nat_lit 100) ec48127_8529_1_240

omit g in
@[reducible] noncomputable def ec48127_8529_1_292 :
    Nat :=
  ec48127_8529_1_142 ec48127_8529_1_64

omit g in
@[reducible] noncomputable def ec48127_8529_1_293 :
    Nat :=
  ec48127_8529_1_129 ec48127_8529_1_59

omit g in
@[reducible] noncomputable def ec48127_8529_1_294 :
    Nat :=
  ec48127_8529_1_153 ec48127_8529_1_65

omit g in
@[reducible] noncomputable def ec48127_8529_1_295 :
    Nat :=
  Nat.mul (nat_lit 69) ec48127_8529_1_257

omit g in
@[reducible] noncomputable def ec48127_8529_1_296 :
    Nat :=
  Nat.add (nat_lit 0) ec48127_8529_1_261

omit g in
@[reducible] noncomputable def ec48127_8529_1_298 :
    Nat :=
  ec48127_8529_1_131 ec48127_8529_1_57

omit g in
@[reducible] noncomputable def ec48127_8529_1_300 :
    Nat :=
  Nat.mul (nat_lit 100) ec48127_8529_1_228

omit g in
@[reducible] noncomputable def ec48127_8529_1_302 :
    Nat :=
  Nat.mul (nat_lit 128) ec48127_8529_1_265

omit g in
@[reducible] noncomputable def ec48127_8529_1_305 :
    Nat :=
  Nat.mul (nat_lit 65536) ec48127_8529_1_230

omit g in
@[reducible] noncomputable def ec48127_8529_1_306 :
    Nat :=
  Nat.mul (nat_lit 594) ec48127_8529_1_222

omit g in
@[reducible] noncomputable def ec48127_8529_1_308 :
    Nat :=
  ec48127_8529_1_135 ec48127_8529_1_68

omit g in
@[reducible] noncomputable def ec48127_8529_1_309 :
    Nat :=
  ec48127_8529_1_141 ec48127_8529_1_59

omit g in
@[reducible] noncomputable def ec48127_8529_1_311 :
    Nat :=
  ec48127_8529_1_208 ec48127_8529_1_3

omit g in
@[reducible] noncomputable def ec48127_8529_1_313 :
    Nat :=
  Nat.mul (nat_lit 5865) ec48127_8529_1_260

omit g in
@[reducible] noncomputable def ec48127_8529_1_314 :
    Nat :=
  ec48127_8529_1_155 ec48127_8529_1_67

omit g in
@[reducible] noncomputable def ec48127_8529_1_316 :
    Nat :=
  ec48127_8529_1_130 ec48127_8529_1_67

omit g in
@[reducible] noncomputable def ec48127_8529_1_317 :
    Nat :=
  ec48127_8529_1_205 ec48127_8529_1_3

omit g in
@[reducible] noncomputable def ec48127_8529_1_318 :
    Nat :=
  ec48127_8529_1_150 ec48127_8529_1_77

omit g in
@[reducible] noncomputable def ec48127_8529_1_319 :
    Nat :=
  ec48127_8529_1_132 ec48127_8529_1_64

omit g in
@[reducible] noncomputable def ec48127_8529_1_320 :
    Nat :=
  ec48127_8529_1_134 ec48127_8529_1_68

omit g in
@[reducible] noncomputable def ec48127_8529_1_321 :
    Nat :=
  ec48127_8529_1_143 ec48127_8529_1_78

omit g in
@[reducible] noncomputable def ec48127_8529_1_322 :
    Nat :=
  ec48127_8529_1_209 ec48127_8529_1_26

omit g in
@[reducible] noncomputable def ec48127_8529_1_323 :
    Nat :=
  ec48127_8529_1_214 ec48127_8529_1_26

omit g in
@[reducible] noncomputable def ec48127_8529_1_325 :
    Nat :=
  ec48127_8529_1_154 ec48127_8529_1_77

omit g in
@[reducible] noncomputable def ec48127_8529_1_326 :
    Nat :=
  ec48127_8529_1_133 ec48127_8529_1_57

omit g in
@[reducible] noncomputable def ec48127_8529_1_328 :
    Nat :=
  Nat.mul (nat_lit 256) ec48127_8529_1_259

omit g in
@[reducible] noncomputable def ec48127_8529_1_329 :
    Nat :=
  Nat.mul (nat_lit 20493) ec48127_8529_1_257

omit g in
@[reducible] noncomputable def ec48127_8529_1_330 :
    Nat → Nat :=
  Nat.add ec48127_8529_1_313

omit g in
@[reducible] noncomputable def ec48127_8529_1_333 :
    Nat :=
  ec48127_8529_1_214 ec48127_8529_1_54

omit g in
@[reducible] noncomputable def ec48127_8529_1_335 :
    Nat :=
  Nat.mul (nat_lit 12800) ec48127_8529_1_316

omit g in
@[reducible] noncomputable def ec48127_8529_1_337 :
    Nat :=
  Nat.mul (nat_lit 256) ec48127_8529_1_325

omit g in
@[reducible] noncomputable def ec48127_8529_1_338 :
    Nat :=
  Nat.mul (nat_lit 10) ec48127_8529_1_314

omit g in
@[reducible] noncomputable def ec48127_8529_1_342 :
    Nat :=
  Nat.add (nat_lit 0) ec48127_8529_1_294

omit g in
@[reducible] noncomputable def ec48127_8529_1_346 :
    Nat :=
  ec48127_8529_1_208 ec48127_8529_1_52

omit g in
@[reducible] noncomputable def ec48127_8529_1_347 :
    Nat :=
  ec48127_8529_1_209 ec48127_8529_1_54

omit g in
@[reducible] noncomputable def ec48127_8529_1_348 :
    Nat :=
  Nat.mul (nat_lit 256) ec48127_8529_1_309

omit g in
@[reducible] noncomputable def ec48127_8529_1_350 :
    Nat :=
  ec48127_8529_1_205 ec48127_8529_1_52

omit g in
@[reducible] noncomputable def ec48127_8529_1_354 :
    Nat :=
  ec48127_8529_1_205 ec48127_8529_1_102

omit g in
@[reducible] noncomputable def ec48127_8529_1_357 :
    Nat :=
  Nat.mul (nat_lit 256) ec48127_8529_1_346

omit g in
@[reducible] noncomputable def ec48127_8529_1_358 :
    Nat :=
  ec48127_8529_1_208 ec48127_8529_1_102

omit g in
@[reducible] noncomputable def ec48127_8529_1_361 :
    Nat :=
  Nat.mul (nat_lit 100) ec48127_8529_1_333

omit g in
@[reducible] noncomputable def ec48127_8529_1_364 :
    Nat :=
  ec48127_8529_1_214 ec48127_8529_1_124

omit g in
@[reducible] noncomputable def ec48127_8529_1_366 :
    Nat :=
  Nat.mul (nat_lit 10) ec48127_8529_1_347

omit g in
@[reducible] noncomputable def ec48127_8529_1_368 :
    Nat :=
  ec48127_8529_1_209 ec48127_8529_1_124

omit g in
@[reducible] noncomputable def ec48127_8529_1_370 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 19)) ec48127_8529_1_342

omit g in
@[reducible] noncomputable def ec48127_8529_1_374 :
    Nat :=
  Nat.mul (nat_lit 1280) ec48127_8529_1_364

omit g in
@[reducible] noncomputable def ec48127_8529_1_379 :
    Nat :=
  Nat.add ec48127_8529_1_176 ec48127_8529_1_173

omit g in
@[reducible] noncomputable def ec48127_8529_1_385 :
    Nat :=
  Nat.add ec48127_8529_1_162 ec48127_8529_1_163

omit g in
@[reducible] noncomputable def ec48127_8529_1_387 :
    Nat :=
  Nat.mul (nat_lit 256) ec48127_8529_1_358

omit g in
@[reducible] noncomputable def ec48127_8529_1_393 :
    Nat :=
  Nat.add ec48127_8529_1_168 ec48127_8529_1_243

omit g in
@[reducible] noncomputable def ec48127_8529_1_400 :
    Nat :=
  Nat.add ec48127_8529_1_202 ec48127_8529_1_326

omit g in
@[reducible] noncomputable def ec48127_8529_1_401 :
    Nat :=
  Nat.add ec48127_8529_1_319 ec48127_8529_1_182

omit g in
@[reducible] noncomputable def ec48127_8529_1_403 :
    Nat :=
  Nat.add ec48127_8529_1_326 ec48127_8529_1_195

omit g in
@[reducible] noncomputable def ec48127_8529_1_416 :
    Nat :=
  Nat.add ec48127_8529_1_321 ec48127_8529_1_224

omit g in
@[reducible] noncomputable def ec48127_8529_1_417 :
    Nat :=
  Nat.add ec48127_8529_1_247 ec48127_8529_1_300

omit g in
@[reducible] noncomputable def ec48127_8529_1_418 :
    Nat :=
  Nat.add ec48127_8529_1_253 ec48127_8529_1_290

omit g in
@[reducible] noncomputable def ec48127_8529_1_419 :
    Nat :=
  Nat.add ec48127_8529_1_273 ec48127_8529_1_302

omit g in
@[reducible] noncomputable def ec48127_8529_1_420 :
    Nat :=
  Nat.add ec48127_8529_1_293 ec48127_8529_1_223

omit g in
@[reducible] noncomputable def ec48127_8529_1_422 :
    Nat :=
  Nat.add ec48127_8529_1_268 ec48127_8529_1_292

omit g in
@[reducible] noncomputable def ec48127_8529_1_423 :
    Nat :=
  Nat.add ec48127_8529_1_231 ec48127_8529_1_320

omit g in
@[reducible] noncomputable def ec48127_8529_1_433 :
    Nat :=
  Nat.add ec48127_8529_1_338 ec48127_8529_1_236

omit g in
@[reducible] noncomputable def ec48127_8529_1_435 :
    Nat :=
  Nat.add ec48127_8529_1_251 ec48127_8529_1_335

omit g in
@[reducible] noncomputable def ec48127_8529_1_437 :
    Nat :=
  Nat.add ec48127_8529_1_272 ec48127_8529_1_348

omit g in
@[reducible] noncomputable def ec48127_8529_1_438 :
    Nat :=
  ec48127_8529_1_1 ec48127_8529_1_419

omit g in
@[reducible] noncomputable def ec48127_8529_1_439 :
    Nat :=
  ec48127_8529_1_5 ec48127_8529_1_423

omit g in
@[reducible] noncomputable def ec48127_8529_1_440 :
    Nat :=
  ec48127_8529_1_19 ec48127_8529_1_420

omit g in
@[reducible] noncomputable def ec48127_8529_1_441 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 593)) ec48127_8529_1_418

omit g in
@[reducible] noncomputable def ec48127_8529_1_446 :
    Nat :=
  Nat.add ec48127_8529_1_306 ec48127_8529_1_337

omit g in
@[reducible] noncomputable def ec48127_8529_1_454 :
    Nat :=
  ec48127_8529_1_28 ec48127_8529_1_433

omit g in
@[reducible] noncomputable def ec48127_8529_1_455 :
    Nat :=
  ec48127_8529_1_10 ec48127_8529_1_435

omit g in
@[reducible] noncomputable def ec48127_8529_1_461 :
    Nat :=
  Nat.add ec48127_8529_1_295 ec48127_8529_1_361

omit g in
@[reducible] noncomputable def ec48127_8529_1_463 :
    Nat :=
  ec48127_8529_1_330 ec48127_8529_1_357

omit g in
theorem ec48127_8529_1_468 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7817220) ec48127_8529_1_56 (ec48127_8529_1_425 B K) ec48127_8529_1_56 (ec48127_8529_1_425 B K) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 7817220) ec48127_8529_1_56 (ec48127_8529_1_425 B K)

omit g in
@[reducible] noncomputable def ec48127_8529_1_469 :
    Nat :=
  ec48127_8529_1_5 ec48127_8529_1_446

omit g in
theorem ec48127_8529_1_470 :
    ∀ (B K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7817220) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7817220) ec48127_8529_1_56 (ec48127_8529_1_425 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7817220) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7817220) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7817220) ec48127_8529_1_56 (ec48127_8529_1_425 B K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_8529_1_56 d) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 7817220) ec48127_8529_1_56 (ec48127_8529_1_425 B K)

omit g in
theorem ec48127_8529_1_472 :
    ∀ (B K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7817220) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7817220) ec48127_8529_1_56 (ec48127_8529_1_425 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7817220) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7817220) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7817220) ec48127_8529_1_56 (ec48127_8529_1_425 B K)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_8529_1_56 d) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 7817220) ec48127_8529_1_56 (ec48127_8529_1_425 B K)

omit g in
@[reducible] noncomputable def ec48127_8529_1_473 :
    Nat :=
  Nat.add ec48127_8529_1_350 ec48127_8529_1_354

omit g in
@[reducible] noncomputable def ec48127_8529_1_476 :
    Nat :=
  Nat.add ec48127_8529_1_329 ec48127_8529_1_374

omit g in
theorem ec48127_8529_1_478 :
    ∀ (B K x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_467 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_467 B K) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_467 B K) (Nat.add k l) Bool.true :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec48127_8529_1_467 B K)

omit g in
@[reducible] noncomputable def ec48127_8529_1_480 :
    Nat :=
  ec48127_8529_1_330 ec48127_8529_1_387

omit g in
@[reducible] noncomputable def ec48127_8529_1_482 :
    Nat :=
  ec48127_8529_1_19 ec48127_8529_1_463

omit g in
@[reducible] noncomputable def ec48127_8529_1_484 :
    Nat :=
  ec48127_8529_1_28 ec48127_8529_1_461

omit g in
@[reducible] noncomputable def ec48127_8529_1_485 :
    Nat :=
  Nat.add ec48127_8529_1_366 ec48127_8529_1_368

omit g in
@[reducible] noncomputable def ec48127_8529_1_486 :
    Nat :=
  Nat.add ec48127_8529_1_401 ec48127_8529_1_266

omit g in
@[reducible] noncomputable def ec48127_8529_1_489 :
    Nat :=
  Nat.add ec48127_8529_1_221 ec48127_8529_1_403

omit g in
@[reducible] noncomputable def ec48127_8529_1_496 :
    Nat :=
  ec48127_8529_1_19 ec48127_8529_1_480

omit g in
@[reducible] noncomputable def ec48127_8529_1_499 :
    Nat :=
  ec48127_8529_1_5 ec48127_8529_1_476

omit g in
theorem ec48127_8529_1_513 :
    ∀ (B K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec48127_8529_1_109 (ec48127_8529_1_444 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec48127_8529_1_109 (ec48127_8529_1_444 B K)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_8529_1_109 d) :=
  fun (B K : Real) ↦ ec48127_8529_1_194 (ec48127_8529_1_444 B K)

omit g in
theorem ec48127_8529_1_516 :
    ∀ (B K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec48127_8529_1_109 (ec48127_8529_1_444 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec48127_8529_1_109 (ec48127_8529_1_444 B K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_8529_1_109 d) :=
  fun (B K : Real) ↦ ec48127_8529_1_180 (ec48127_8529_1_444 B K)

omit g in
theorem ec48127_8529_1_517 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec48127_8529_1_109 (ec48127_8529_1_444 B K) ec48127_8529_1_109 (ec48127_8529_1_444 B K) :=
  fun (B K : Real) ↦ ec48127_8529_1_190 (ec48127_8529_1_444 B K)

omit g in
theorem ec48127_8529_1_520 :
    ∀ (B K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec48127_8529_1_109 (ec48127_8529_1_444 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec48127_8529_1_109 (ec48127_8529_1_444 B K) d t :=
  fun (B K : Real) ↦ ec48127_8529_1_160 (ec48127_8529_1_444 B K)

omit g in
@[reducible] noncomputable def ec48127_8529_1_523 :
    Nat :=
  Nat.add ec48127_8529_1_305 ec48127_8529_1_416

omit g in
theorem ec48127_8529_1_527 :
    ∀ (B K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_515 B K) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_515 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec48127_8529_1_515 B K)

omit g in
theorem ec48127_8529_1_533 :
    ∀ (B K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_515 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_515 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec48127_8529_1_515 B K)

omit g in
theorem ec48127_8529_1_545 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec48127_8529_1_120 ec48127_8529_1_456 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec48127_8529_1_120 ec48127_8529_1_456 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1382920) ec48127_8529_1_120 ec48127_8529_1_456

omit g in
theorem ec48127_8529_1_546 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec48127_8529_1_120 ec48127_8529_1_456 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1382920) ec48127_8529_1_120 ec48127_8529_1_456) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_8529_1_120 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1382920) ec48127_8529_1_120 ec48127_8529_1_456

omit g in
theorem ec48127_8529_1_547 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec48127_8529_1_120 ec48127_8529_1_456 ec48127_8529_1_120 ec48127_8529_1_456 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1382920) ec48127_8529_1_120 ec48127_8529_1_456

omit g in
theorem ec48127_8529_1_549 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec48127_8529_1_120 ec48127_8529_1_456 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1382920) ec48127_8529_1_120 ec48127_8529_1_456) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_8529_1_120 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1382920) ec48127_8529_1_120 ec48127_8529_1_456

omit g in
theorem ec48127_8529_1_550 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec48127_8529_1_548 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec48127_8529_1_548 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec48127_8529_1_548

omit g in
theorem ec48127_8529_1_552 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec48127_8529_1_548 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec48127_8529_1_548 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec48127_8529_1_548

omit g in
theorem ec48127_8529_1_553 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec48127_8529_1_548 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec48127_8529_1_548 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec48127_8529_1_548

omit g in
@[reducible] noncomputable def ec48127_8529_1_565 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 127)) ec48127_8529_1_523

omit g in
theorem ec48127_8529_1_581 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec48127_8529_1_50 ec48127_8529_1_503 ec48127_8529_1_50 ec48127_8529_1_503 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 676) ec48127_8529_1_50 ec48127_8529_1_503

omit g in
theorem ec48127_8529_1_585 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec48127_8529_1_50 ec48127_8529_1_503 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676) ec48127_8529_1_50 ec48127_8529_1_503) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_8529_1_50 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 676) ec48127_8529_1_50 ec48127_8529_1_503

omit g in
theorem ec48127_8529_1_586 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec48127_8529_1_50 ec48127_8529_1_503 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676) ec48127_8529_1_50 ec48127_8529_1_503) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_8529_1_50 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 676) ec48127_8529_1_50 ec48127_8529_1_503

omit g in
theorem ec48127_8529_1_592 :
    ∀ (B K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7817224) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7817224) ec48127_8529_1_48 (ec48127_8529_1_521 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7817224) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7817224) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7817224) ec48127_8529_1_48 (ec48127_8529_1_521 B K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_8529_1_48 d) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 7817224) ec48127_8529_1_48 (ec48127_8529_1_521 B K)

omit g in
theorem ec48127_8529_1_597 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7817224) ec48127_8529_1_48 (ec48127_8529_1_521 B K) ec48127_8529_1_48 (ec48127_8529_1_521 B K) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 7817224) ec48127_8529_1_48 (ec48127_8529_1_521 B K)

omit g in
theorem ec48127_8529_1_601 :
    ∀ (B K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7817224) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7817224) ec48127_8529_1_48 (ec48127_8529_1_521 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7817224) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7817224) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7817224) ec48127_8529_1_48 (ec48127_8529_1_521 B K)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_8529_1_48 d) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 7817224) ec48127_8529_1_48 (ec48127_8529_1_521 B K)

omit g in
theorem ec48127_8529_1_604 :
    ∀ (B K x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_598 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_598 B K) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_598 B K) (Nat.add k l) Bool.true :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec48127_8529_1_598 B K)

omit g in
@[reducible] noncomputable def ec48127_8529_1_607 :
    Nat :=
  Nat.add ec48127_8529_1_473 ec48127_8529_1_311

omit g in
theorem ec48127_8529_1_617 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec48127_8529_1_430 K J) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec48127_8529_1_430 K J) (ec48127_8529_1_390 B K H a i))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec48127_8529_1_430 K J) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec48127_8529_1_430 K J) (ec48127_8529_1_390 B K H a i))) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec48127_8529_1_430 K J) (ec48127_8529_1_390 B K H a i))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@Nat.cast.{0} Real Real.instNatCast (ec48127_8529_1_390 B K H a i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec48127_8529_1_430 K J)))) (And (@LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast (ec48127_8529_1_390 B K H a i)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec48127_8529_1_430 K J) (ec48127_8529_1_390 B K H a i)) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec48127_8529_1_430 K J) → @LE.le.{0} Real Real.instLE (ec48127_8529_1_430 K J) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Nat.cast.{0} Real Real.instNatCast (ec48127_8529_1_390 B K H a i)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec48127_8529_1_430 K J) (ec48127_8529_1_390 B K H a i)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))))) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.pow_rules Bool.false (ec48127_8529_1_430 K J) (ec48127_8529_1_390 B K H a i)

omit g in
@[reducible] noncomputable def ec48127_8529_1_619 :
    Nat :=
  Nat.add ec48127_8529_1_485 ec48127_8529_1_323

omit g in
@[reducible] noncomputable def ec48127_8529_1_625 :
    Nat :=
  ec48127_8529_1_1 ec48127_8529_1_607

omit g in
theorem ec48127_8529_1_626 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec48127_8529_1_430 K J) (ec48127_8529_1_390 B K H a i))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@Nat.cast.{0} Real Real.instNatCast (ec48127_8529_1_390 B K H a i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec48127_8529_1_430 K J))) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ (ec48127_8529_1_617 B K H a J i).2.2.1

omit g in
theorem ec48127_8529_1_635 :
    ∀ (B K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1571029504) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1571029504) ec48127_8529_1_110 (ec48127_8529_1_572 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1571029504) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1571029504) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1571029504) ec48127_8529_1_110 (ec48127_8529_1_572 B K)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_8529_1_110 d) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1571029504) ec48127_8529_1_110 (ec48127_8529_1_572 B K)

omit g in
@[reducible] noncomputable def ec48127_8529_1_638 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 127999)) ec48127_8529_1_619

omit g in
theorem ec48127_8529_1_640 :
    ∀ (B K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1571029504) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1571029504) ec48127_8529_1_110 (ec48127_8529_1_572 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1571029504) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1571029504) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1571029504) ec48127_8529_1_110 (ec48127_8529_1_572 B K) d t :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1571029504) ec48127_8529_1_110 (ec48127_8529_1_572 B K)

omit g in
theorem ec48127_8529_1_641 :
    ∀ (B K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1571029504) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1571029504) ec48127_8529_1_110 (ec48127_8529_1_572 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1571029504) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1571029504) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1571029504) ec48127_8529_1_110 (ec48127_8529_1_572 B K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_8529_1_110 d) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1571029504) ec48127_8529_1_110 (ec48127_8529_1_572 B K)

omit g in
theorem ec48127_8529_1_643 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1571029504) ec48127_8529_1_110 (ec48127_8529_1_572 B K) ec48127_8529_1_110 (ec48127_8529_1_572 B K) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1571029504) ec48127_8529_1_110 (ec48127_8529_1_572 B K)

omit g in
theorem ec48127_8529_1_650 :
    ∀ (B K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_644 B K) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_644 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec48127_8529_1_644 B K)

omit g in
theorem ec48127_8529_1_652 :
    ∀ (B K : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_644 B K) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_644 B K) (Nat.mul (Nat.succ n) k) s :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec48127_8529_1_644 B K)

omit g in
theorem ec48127_8529_1_654 :
    ∀ (B K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_644 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_644 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec48127_8529_1_644 B K)

omit g in
theorem ec48127_8529_1_655 :
    ∀ (B K x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_644 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_644 B K) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_644 B K) (Nat.add k l) Bool.true :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec48127_8529_1_644 B K)

omit g in
theorem ec48127_8529_1_659 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec48127_8529_1_174 ec48127_8529_1_582 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec48127_8529_1_174 ec48127_8529_1_582 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 17874000) ec48127_8529_1_174 ec48127_8529_1_582

omit g in
theorem ec48127_8529_1_664 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec48127_8529_1_174 ec48127_8529_1_582 ec48127_8529_1_174 ec48127_8529_1_582 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 17874000) ec48127_8529_1_174 ec48127_8529_1_582

omit g in
theorem ec48127_8529_1_668 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec48127_8529_1_174 ec48127_8529_1_582 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec48127_8529_1_174 ec48127_8529_1_582) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_8529_1_174 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 17874000) ec48127_8529_1_174 ec48127_8529_1_582

omit g in
theorem ec48127_8529_1_669 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec48127_8529_1_174 ec48127_8529_1_582 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec48127_8529_1_174 ec48127_8529_1_582) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_8529_1_174 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 17874000) ec48127_8529_1_174 ec48127_8529_1_582

omit g in
theorem ec48127_8529_1_670 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec48127_8529_1_666 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec48127_8529_1_666 y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec48127_8529_1_666 (Nat.add k l) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec48127_8529_1_666

omit g in
theorem ec48127_8529_1_671 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec48127_8529_1_666 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec48127_8529_1_666 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec48127_8529_1_666

omit g in
theorem ec48127_8529_1_672 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec48127_8529_1_666 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec48127_8529_1_666 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec48127_8529_1_666 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec48127_8529_1_666

omit g in
@[reducible] noncomputable def ec48127_8529_1_673 :
    Nat :=
  Nat.add ec48127_8529_1_437 ec48127_8529_1_440

omit g in
theorem ec48127_8529_1_674 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec48127_8529_1_666 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec48127_8529_1_666 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec48127_8529_1_666

omit g in
theorem ec48127_8529_1_676 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec48127_8529_1_666 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec48127_8529_1_666 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec48127_8529_1_666

omit g in
theorem ec48127_8529_1_677 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec48127_8529_1_127 ec48127_8529_1_615 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec48127_8529_1_127 ec48127_8529_1_615 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 503944) ec48127_8529_1_127 ec48127_8529_1_615

omit g in
theorem ec48127_8529_1_678 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec48127_8529_1_127 ec48127_8529_1_615 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec48127_8529_1_127 ec48127_8529_1_615) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_8529_1_127 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 503944) ec48127_8529_1_127 ec48127_8529_1_615

omit g in
theorem ec48127_8529_1_680 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec48127_8529_1_127 ec48127_8529_1_615 ec48127_8529_1_127 ec48127_8529_1_615 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 503944) ec48127_8529_1_127 ec48127_8529_1_615

omit g in
theorem ec48127_8529_1_681 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec48127_8529_1_127 ec48127_8529_1_615 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec48127_8529_1_127 ec48127_8529_1_615) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_8529_1_127 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 503944) ec48127_8529_1_127 ec48127_8529_1_615

omit g in
theorem ec48127_8529_1_687 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec48127_8529_1_99 ec48127_8529_1_614 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec48127_8529_1_99 ec48127_8529_1_614) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_8529_1_99 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1076) ec48127_8529_1_99 ec48127_8529_1_614

omit g in
theorem ec48127_8529_1_690 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec48127_8529_1_99 ec48127_8529_1_614 ec48127_8529_1_99 ec48127_8529_1_614 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1076) ec48127_8529_1_99 ec48127_8529_1_614

omit g in
theorem ec48127_8529_1_691 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec48127_8529_1_99 ec48127_8529_1_614 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec48127_8529_1_99 ec48127_8529_1_614 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1076) ec48127_8529_1_99 ec48127_8529_1_614

omit g in
theorem ec48127_8529_1_692 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec48127_8529_1_99 ec48127_8529_1_614 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec48127_8529_1_99 ec48127_8529_1_614) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_8529_1_99 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1076) ec48127_8529_1_99 ec48127_8529_1_614

omit g in
theorem ec48127_8529_1_693 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec48127_8529_1_689 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec48127_8529_1_689 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec48127_8529_1_689

omit g in
theorem ec48127_8529_1_694 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec48127_8529_1_689 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec48127_8529_1_689 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec48127_8529_1_689

omit g in
theorem ec48127_8529_1_695 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec48127_8529_1_685 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec48127_8529_1_685 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec48127_8529_1_685

omit g in
theorem ec48127_8529_1_696 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec48127_8529_1_685 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec48127_8529_1_685 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec48127_8529_1_685

omit g in
theorem ec48127_8529_1_697 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec48127_8529_1_685 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec48127_8529_1_685 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec48127_8529_1_685

omit g in
theorem ec48127_8529_1_712 :
    ∀ (B K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12797952) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12797952) ec48127_8529_1_161 (ec48127_8529_1_620 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12797952) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12797952) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12797952) ec48127_8529_1_161 (ec48127_8529_1_620 B K) d t :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12797952) ec48127_8529_1_161 (ec48127_8529_1_620 B K)

omit g in
theorem ec48127_8529_1_713 :
    ∀ (B K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12797952) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12797952) ec48127_8529_1_161 (ec48127_8529_1_620 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12797952) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12797952) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12797952) ec48127_8529_1_161 (ec48127_8529_1_620 B K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_8529_1_161 d) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12797952) ec48127_8529_1_161 (ec48127_8529_1_620 B K)

omit g in
theorem ec48127_8529_1_714 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12797952) ec48127_8529_1_161 (ec48127_8529_1_620 B K) ec48127_8529_1_161 (ec48127_8529_1_620 B K) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12797952) ec48127_8529_1_161 (ec48127_8529_1_620 B K)

omit g in
theorem ec48127_8529_1_715 :
    ∀ (B K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12797952) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12797952) ec48127_8529_1_161 (ec48127_8529_1_620 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12797952) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12797952) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12797952) ec48127_8529_1_161 (ec48127_8529_1_620 B K)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_8529_1_161 d) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12797952) ec48127_8529_1_161 (ec48127_8529_1_620 B K)

omit g in
theorem ec48127_8529_1_721 :
    ∀ (B K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_716 B K) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_716 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec48127_8529_1_716 B K)

omit g in
theorem ec48127_8529_1_722 :
    ∀ (B K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_716 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_716 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec48127_8529_1_716 B K)

omit g in
theorem ec48127_8529_1_727 :
    ∀ (B K : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_716 B K) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_716 B K) (Nat.mul (Nat.succ n) k) s :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec48127_8529_1_716 B K)

omit g in
theorem ec48127_8529_1_731 :
    ∀ (B K : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_716 B K) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_716 B K) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_716 B K) (Nat.add k l) (Bool.or s t) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec48127_8529_1_716 B K)

omit g in
theorem ec48127_8529_1_740 :
    ∀ (B K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec48127_8529_1_126 (ec48127_8529_1_658 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec48127_8529_1_126 (ec48127_8529_1_658 B K) d t :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 16) ec48127_8529_1_126 (ec48127_8529_1_658 B K)

omit g in
theorem ec48127_8529_1_742 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7817228) ec48127_8529_1_116 (ec48127_8529_1_657 B K) ec48127_8529_1_116 (ec48127_8529_1_657 B K) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 7817228) ec48127_8529_1_116 (ec48127_8529_1_657 B K)

omit g in
theorem ec48127_8529_1_746 :
    ∀ (B K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7817228) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7817228) ec48127_8529_1_116 (ec48127_8529_1_657 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7817228) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7817228) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7817228) ec48127_8529_1_116 (ec48127_8529_1_657 B K)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_8529_1_116 d) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 7817228) ec48127_8529_1_116 (ec48127_8529_1_657 B K)

omit g in
theorem ec48127_8529_1_748 :
    ∀ (B K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7817228) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7817228) ec48127_8529_1_116 (ec48127_8529_1_657 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7817228) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7817228) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7817228) ec48127_8529_1_116 (ec48127_8529_1_657 B K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_8529_1_116 d) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 7817228) ec48127_8529_1_116 (ec48127_8529_1_657 B K)

omit g in
theorem ec48127_8529_1_750 :
    ∀ (B K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec48127_8529_1_126 (ec48127_8529_1_658 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec48127_8529_1_126 (ec48127_8529_1_658 B K)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_8529_1_126 d) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 16) ec48127_8529_1_126 (ec48127_8529_1_658 B K)

omit g in
theorem ec48127_8529_1_751 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec48127_8529_1_126 (ec48127_8529_1_658 B K) ec48127_8529_1_126 (ec48127_8529_1_658 B K) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 16) ec48127_8529_1_126 (ec48127_8529_1_658 B K)

omit g in
theorem ec48127_8529_1_754 :
    ∀ (B K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec48127_8529_1_126 (ec48127_8529_1_658 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec48127_8529_1_126 (ec48127_8529_1_658 B K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_8529_1_126 d) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 16) ec48127_8529_1_126 (ec48127_8529_1_658 B K)

omit g in
theorem ec48127_8529_1_755 :
    ∀ (B K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7817228) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7817228) ec48127_8529_1_116 (ec48127_8529_1_657 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7817228) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7817228) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7817228) ec48127_8529_1_116 (ec48127_8529_1_657 B K) d t :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 7817228) ec48127_8529_1_116 (ec48127_8529_1_657 B K)

omit g in
theorem ec48127_8529_1_776 :
    ∀ (B K : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_644 B K) ec48127_8529_1_91 ec48127_8529_1_172 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_644 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec48127_8529_1_91) (Nat.mul n ec48127_8529_1_172) :=
  fun (B K : Real) ↦ ec48127_8529_1_650 B K ec48127_8529_1_91 ec48127_8529_1_172

omit g in
theorem ec48127_8529_1_778 :
    ∀ (B K y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_716 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec48127_8529_1_149) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_716 B K) y l → @LT.lt.{0} Real Real.instLT ec48127_8529_1_149 y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_716 B K) (Nat.add k l) Bool.true :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec48127_8529_1_716 B K) ec48127_8529_1_149

omit g in
theorem ec48127_8529_1_784 :
    ∀ (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec48127_8529_1_666 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec48127_8529_1_91) ec48127_8529_1_257 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec48127_8529_1_666 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec48127_8529_1_91)) (Nat.mul n ec48127_8529_1_257) :=
  ec48127_8529_1_671 ec48127_8529_1_91 ec48127_8529_1_257

omit g in
theorem ec48127_8529_1_785 :
    ∀ (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec48127_8529_1_109 (ec48127_8529_1_759 B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec48127_8529_1_109 (ec48127_8529_1_759 B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_8529_1_109 d) :=
  fun (B : Real) ↦ ec48127_8529_1_180 (ec48127_8529_1_759 B)

omit g in
theorem ec48127_8529_1_786 :
    ∀ (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec48127_8529_1_109 (ec48127_8529_1_759 B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec48127_8529_1_109 (ec48127_8529_1_759 B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_8529_1_109 d) :=
  fun (B : Real) ↦ ec48127_8529_1_194 (ec48127_8529_1_759 B)

omit g in
theorem ec48127_8529_1_788 :
    ∀ (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec48127_8529_1_109 (ec48127_8529_1_759 B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec48127_8529_1_109 (ec48127_8529_1_759 B) d t :=
  fun (B : Real) ↦ ec48127_8529_1_160 (ec48127_8529_1_759 B)

omit g in
theorem ec48127_8529_1_790 :
    ∀ (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec48127_8529_1_109 (ec48127_8529_1_759 B) ec48127_8529_1_109 (ec48127_8529_1_759 B) :=
  fun (B : Real) ↦ ec48127_8529_1_190 (ec48127_8529_1_759 B)

omit g in
theorem ec48127_8529_1_791 :
    ∀ (B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_789 B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_789 B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec48127_8529_1_789 B)

omit g in
theorem ec48127_8529_1_794 :
    ∀ (B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_789 B) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_789 B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec48127_8529_1_789 B)

omit g in
theorem ec48127_8529_1_795 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec48127_8529_1_109 ec48127_8529_1_762 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec48127_8529_1_109 ec48127_8529_1_762) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_8529_1_109 d) :=
  ec48127_8529_1_180 ec48127_8529_1_762

omit g in
theorem ec48127_8529_1_796 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec48127_8529_1_109 ec48127_8529_1_762 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec48127_8529_1_109 ec48127_8529_1_762 d t :=
  ec48127_8529_1_160 ec48127_8529_1_762

omit g in
theorem ec48127_8529_1_798 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec48127_8529_1_109 ec48127_8529_1_762 ec48127_8529_1_109 ec48127_8529_1_762 :=
  ec48127_8529_1_190 ec48127_8529_1_762

omit g in
theorem ec48127_8529_1_799 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec48127_8529_1_109 ec48127_8529_1_762 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec48127_8529_1_109 ec48127_8529_1_762) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_8529_1_109 d) :=
  ec48127_8529_1_194 ec48127_8529_1_762

omit g in
theorem ec48127_8529_1_800 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec48127_8529_1_793 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec48127_8529_1_793 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec48127_8529_1_793

omit g in
theorem ec48127_8529_1_801 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec48127_8529_1_793 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec48127_8529_1_793 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec48127_8529_1_793

omit g in
theorem ec48127_8529_1_805 :
    ∀ (B K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 88) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 88) ec48127_8529_1_115 (ec48127_8529_1_783 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 88) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 88) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 88) ec48127_8529_1_115 (ec48127_8529_1_783 B K) d t :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 88) ec48127_8529_1_115 (ec48127_8529_1_783 B K)

omit g in
theorem ec48127_8529_1_806 :
    ∀ (B K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 88) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 88) ec48127_8529_1_115 (ec48127_8529_1_783 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 88) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 88) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 88) ec48127_8529_1_115 (ec48127_8529_1_783 B K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_8529_1_115 d) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 88) ec48127_8529_1_115 (ec48127_8529_1_783 B K)

omit g in
theorem ec48127_8529_1_807 :
    ∀ (B K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 88) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 88) ec48127_8529_1_115 (ec48127_8529_1_783 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 88) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 88) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 88) ec48127_8529_1_115 (ec48127_8529_1_783 B K)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_8529_1_115 d) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 88) ec48127_8529_1_115 (ec48127_8529_1_783 B K)

omit g in
theorem ec48127_8529_1_808 :
    ∀ (B K : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_803 B K) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_803 B K) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_803 B K) (Nat.add k l) (Bool.or s t) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec48127_8529_1_803 B K)

omit g in
theorem ec48127_8529_1_809 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_803 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec48127_8529_1_803 B K)

omit g in
theorem ec48127_8529_1_811 :
    ∀ (B K y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_803 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_803 B K) y l → @LE.le.{0} Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_803 B K) (Nat.add k l) Bool.false :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec48127_8529_1_803 B K) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero

omit g in
theorem ec48127_8529_1_835 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), And (@LE.le.{0} Real Real.instLE (ec48127_8529_1_398 B K) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec48127_8529_1_707 B K H a J i) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec48127_8529_1_398 B K) (ec48127_8529_1_707 B K H a J i)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec48127_8529_1_398 B K) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec48127_8529_1_707 B K H a J i) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec48127_8529_1_398 B K) (ec48127_8529_1_707 B K H a J i))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec48127_8529_1_398 B K) → @LE.le.{0} Real Real.instLE (ec48127_8529_1_398 B K) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec48127_8529_1_398 B K) (ec48127_8529_1_707 B K H a J i)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec48127_8529_1_707 B K H a J i) → @LE.le.{0} Real Real.instLE (ec48127_8529_1_707 B K H a J i) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec48127_8529_1_398 B K) (ec48127_8529_1_707 B K H a J i)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec48127_8529_1_398 B K) (ec48127_8529_1_707 B K H a J i)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec48127_8529_1_398 B K) (ec48127_8529_1_707 B K H a J i))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec48127_8529_1_398 B K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec48127_8529_1_707 B K H a J i)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec48127_8529_1_398 B K) (ec48127_8529_1_707 B K H a J i)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec48127_8529_1_398 B K) (ec48127_8529_1_707 B K H a J i))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec48127_8529_1_398 B K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec48127_8529_1_707 B K H a J i)))))))) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec48127_8529_1_398 B K) (ec48127_8529_1_707 B K H a J i)).2.2.2.2.2.2

omit g in
@[reducible] noncomputable def ec48127_8529_1_836 :
    Nat :=
  Nat.add ec48127_8529_1_496 ec48127_8529_1_625

omit g in
theorem ec48127_8529_1_837 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7817220) ec48127_8529_1_56 (ec48127_8529_1_425 B K) ec48127_8529_1_0 ec48127_8529_1_245 :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 7817220) ec48127_8529_1_56 (ec48127_8529_1_425 B K) ec48127_8529_1_0 (ec48127_8529_1_200 B K) ec48127_8529_1_245 (ec48127_8529_1_468 B K)

omit g in
@[reducible] noncomputable def ec48127_8529_1_846 :
    Nat :=
  Nat.add ec48127_8529_1_499 ec48127_8529_1_638

omit g in
theorem ec48127_8529_1_872 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec48127_8529_1_109 (ec48127_8529_1_444 B K) ec48127_8529_1_59 (ec48127_8529_1_378 K) :=
  fun (B K : Real) ↦ ec48127_8529_1_520 B K ec48127_8529_1_59 (ec48127_8529_1_6 B) (ec48127_8529_1_378 K) (ec48127_8529_1_517 B K)

omit g in
theorem ec48127_8529_1_881 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec48127_8529_1_120 ec48127_8529_1_456 ec48127_8529_1_67 ec48127_8529_1_388 :=
  ec48127_8529_1_545 ec48127_8529_1_67 ec48127_8529_1_44 ec48127_8529_1_388 ec48127_8529_1_547

omit g in
theorem ec48127_8529_1_896 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec48127_8529_1_50 ec48127_8529_1_503 ec48127_8529_1_23 ec48127_8529_1_217 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 676) ec48127_8529_1_50 ec48127_8529_1_503 ec48127_8529_1_23 ec48127_8529_1_395 ec48127_8529_1_217 ec48127_8529_1_581

omit g in
theorem ec48127_8529_1_903 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7817224) ec48127_8529_1_48 (ec48127_8529_1_521 B K) ec48127_8529_1_22 ec48127_8529_1_239 :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 7817224) ec48127_8529_1_48 (ec48127_8529_1_521 B K) ec48127_8529_1_22 (ec48127_8529_1_398 B K) ec48127_8529_1_239 (ec48127_8529_1_597 B K)

omit g in
theorem ec48127_8529_1_905 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7817220) ec48127_8529_1_56 (ec48127_8529_1_425 B K)) ec48127_8529_1_91 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_8529_1_56 (nat_lit 1)) :=
  fun (B K : Real) ↦ ec48127_8529_1_472 B K (nat_lit 1) ec48127_8529_1_91 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7817220)) (ec48127_8529_1_837 B K)

omit g in
theorem ec48127_8529_1_915 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1571029504) ec48127_8529_1_110 (ec48127_8529_1_572 B K) ec48127_8529_1_78 (ec48127_8529_1_429 B K) :=
  fun (B K : Real) ↦ ec48127_8529_1_640 B K ec48127_8529_1_78 (ec48127_8529_1_200 B K) (ec48127_8529_1_429 B K) (ec48127_8529_1_643 B K)

omit g in
theorem ec48127_8529_1_926 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec48127_8529_1_174 ec48127_8529_1_582 ec48127_8529_1_124 ec48127_8529_1_462 :=
  ec48127_8529_1_659 ec48127_8529_1_124 ec48127_8529_1_45 ec48127_8529_1_462 ec48127_8529_1_664

omit g in
theorem ec48127_8529_1_942 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec48127_8529_1_109 (ec48127_8529_1_444 B K) ec48127_8529_1_9 ec48127_8529_1_218 :=
  fun (B K : Real) ↦ ec48127_8529_1_520 B K ec48127_8529_1_9 (ec48127_8529_1_30 K) ec48127_8529_1_218 (ec48127_8529_1_872 B K)

omit g in
theorem ec48127_8529_1_943 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec48127_8529_1_99 ec48127_8529_1_614 ec48127_8529_1_68 ec48127_8529_1_510 :=
  ec48127_8529_1_691 ec48127_8529_1_68 ec48127_8529_1_43 ec48127_8529_1_510 ec48127_8529_1_690

omit g in
theorem ec48127_8529_1_944 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec48127_8529_1_127 ec48127_8529_1_615 ec48127_8529_1_77 ec48127_8529_1_512 :=
  ec48127_8529_1_677 ec48127_8529_1_77 ec48127_8529_1_44 ec48127_8529_1_512 ec48127_8529_1_680

omit g in
theorem ec48127_8529_1_949 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12797952) ec48127_8529_1_161 (ec48127_8529_1_620 B K) ec48127_8529_1_102 (ec48127_8529_1_501 B K) :=
  fun (B K : Real) ↦ ec48127_8529_1_712 B K ec48127_8529_1_102 (ec48127_8529_1_6 B) (ec48127_8529_1_501 B K) (ec48127_8529_1_714 B K)

omit g in
theorem ec48127_8529_1_950 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec48127_8529_1_120 ec48127_8529_1_456 ec48127_8529_1_36 ec48127_8529_1_258 :=
  ec48127_8529_1_545 ec48127_8529_1_36 ec48127_8529_1_45 ec48127_8529_1_258 ec48127_8529_1_881

omit g in
theorem ec48127_8529_1_958 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7817228) ec48127_8529_1_116 (ec48127_8529_1_657 B K) ec48127_8529_1_64 (ec48127_8529_1_518 B K) :=
  fun (B K : Real) ↦ ec48127_8529_1_755 B K ec48127_8529_1_64 (ec48127_8529_1_200 B K) (ec48127_8529_1_518 B K) (ec48127_8529_1_742 B K)

omit g in
theorem ec48127_8529_1_959 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec48127_8529_1_126 (ec48127_8529_1_658 B K) ec48127_8529_1_57 (ec48127_8529_1_514 B K) :=
  fun (B K : Real) ↦ ec48127_8529_1_740 B K ec48127_8529_1_57 (ec48127_8529_1_200 B K) (ec48127_8529_1_514 B K) (ec48127_8529_1_751 B K)

omit g in
theorem ec48127_8529_1_960 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec48127_8529_1_126 (ec48127_8529_1_658 B K)) (ec48127_8529_1_200 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_8529_1_126 ec48127_8529_1_57) :=
  fun (B K : Real) ↦ ec48127_8529_1_750 B K ec48127_8529_1_57 (ec48127_8529_1_200 B K) (ec48127_8529_1_514 B K) (ec48127_8529_1_751 B K)

omit g in
theorem ec48127_8529_1_964 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7817224) ec48127_8529_1_48 (ec48127_8529_1_521 B K)) ec48127_8529_1_91 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_8529_1_48 (nat_lit 1)) :=
  fun (B K : Real) ↦ ec48127_8529_1_601 B K (nat_lit 1) ec48127_8529_1_91 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7817224)) (ec48127_8529_1_903 B K)

omit g in
theorem ec48127_8529_1_980 :
    ∀ (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec48127_8529_1_109 (ec48127_8529_1_759 B) ec48127_8529_1_59 (ec48127_8529_1_380 B) :=
  fun (B : Real) ↦ ec48127_8529_1_788 B ec48127_8529_1_59 ec48127_8529_1_519 (ec48127_8529_1_380 B) (ec48127_8529_1_790 B)

omit g in
theorem ec48127_8529_1_981 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec48127_8529_1_109 ec48127_8529_1_762 ec48127_8529_1_59 ec48127_8529_1_656 :=
  ec48127_8529_1_796 ec48127_8529_1_59 ec48127_8529_1_41 ec48127_8529_1_656 ec48127_8529_1_798

omit g in
theorem ec48127_8529_1_982 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1571029504) ec48127_8529_1_110 (ec48127_8529_1_572 B K) ec48127_8529_1_37 ec48127_8529_1_249 :=
  fun (B K : Real) ↦ ec48127_8529_1_640 B K ec48127_8529_1_37 (ec48127_8529_1_242 B K) ec48127_8529_1_249 (ec48127_8529_1_915 B K)

omit g in
theorem ec48127_8529_1_989 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec48127_8529_1_174 ec48127_8529_1_582 ec48127_8529_1_54 ec48127_8529_1_389 :=
  ec48127_8529_1_659 ec48127_8529_1_54 ec48127_8529_1_43 ec48127_8529_1_389 ec48127_8529_1_926

omit g in
theorem ec48127_8529_1_994 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec48127_8529_1_127 ec48127_8529_1_615 ec48127_8529_1_18 ec48127_8529_1_237 :=
  ec48127_8529_1_677 ec48127_8529_1_18 ec48127_8529_1_395 ec48127_8529_1_237 ec48127_8529_1_944

omit g in
theorem ec48127_8529_1_995 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec48127_8529_1_99 ec48127_8529_1_614 ec48127_8529_1_29 ec48127_8529_1_271 :=
  ec48127_8529_1_691 ec48127_8529_1_29 ec48127_8529_1_395 ec48127_8529_1_271 ec48127_8529_1_943

omit g in
theorem ec48127_8529_1_996 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12797952) ec48127_8529_1_161 (ec48127_8529_1_620 B K) ec48127_8529_1_52 (ec48127_8529_1_427 B K) :=
  fun (B K : Real) ↦ ec48127_8529_1_712 B K ec48127_8529_1_52 (ec48127_8529_1_30 K) (ec48127_8529_1_427 B K) (ec48127_8529_1_949 B K)

omit g in
theorem ec48127_8529_1_1004 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7817228) ec48127_8529_1_116 (ec48127_8529_1_657 B K) ec48127_8529_1_16 ec48127_8529_1_250 :=
  fun (B K : Real) ↦ ec48127_8529_1_755 B K ec48127_8529_1_16 (ec48127_8529_1_398 B K) ec48127_8529_1_250 (ec48127_8529_1_958 B K)

omit g in
theorem ec48127_8529_1_1005 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec48127_8529_1_126 (ec48127_8529_1_658 B K) ec48127_8529_1_25 ec48127_8529_1_241 :=
  fun (B K : Real) ↦ ec48127_8529_1_740 B K ec48127_8529_1_25 (ec48127_8529_1_398 B K) ec48127_8529_1_241 (ec48127_8529_1_959 B K)

omit g in
theorem ec48127_8529_1_1006 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1571029504) ec48127_8529_1_110 (ec48127_8529_1_572 B K)) ec48127_8529_1_91 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_8529_1_110 (nat_lit 1)) :=
  fun (B K : Real) ↦ ec48127_8529_1_635 B K (nat_lit 1) ec48127_8529_1_91 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1571029504)) (ec48127_8529_1_982 B K)

omit g in
theorem ec48127_8529_1_1008 :
    ∀ (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec48127_8529_1_109 (ec48127_8529_1_759 B) ec48127_8529_1_9 ec48127_8529_1_218 :=
  fun (B : Real) ↦ ec48127_8529_1_788 B ec48127_8529_1_9 (ec48127_8529_1_6 B) ec48127_8529_1_218 (ec48127_8529_1_980 B)

omit g in
theorem ec48127_8529_1_1011 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec48127_8529_1_174 ec48127_8529_1_582 ec48127_8529_1_26 ec48127_8529_1_219 :=
  ec48127_8529_1_659 ec48127_8529_1_26 ec48127_8529_1_41 ec48127_8529_1_219 ec48127_8529_1_989

omit g in
theorem ec48127_8529_1_1017 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec48127_8529_1_109 ec48127_8529_1_762 ec48127_8529_1_9 ec48127_8529_1_218 :=
  ec48127_8529_1_796 ec48127_8529_1_9 ec48127_8529_1_519 ec48127_8529_1_218 ec48127_8529_1_981

omit g in
theorem ec48127_8529_1_1019 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12797952) ec48127_8529_1_161 (ec48127_8529_1_620 B K) ec48127_8529_1_3 ec48127_8529_1_252 :=
  fun (B K : Real) ↦ ec48127_8529_1_712 B K ec48127_8529_1_3 (ec48127_8529_1_242 B K) ec48127_8529_1_252 (ec48127_8529_1_996 B K)

omit g in
theorem ec48127_8529_1_1020 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7817228) ec48127_8529_1_116 (ec48127_8529_1_657 B K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec48127_8529_1_91) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_8529_1_116 (nat_lit 1)) :=
  fun (B K : Real) ↦ ec48127_8529_1_748 B K (nat_lit 1) ec48127_8529_1_91 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7817228)) (ec48127_8529_1_1004 B K)

omit g in
theorem ec48127_8529_1_1029 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec48127_8529_1_174 ec48127_8529_1_582) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec48127_8529_1_91) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_8529_1_174 (nat_lit 1)) :=
  ec48127_8529_1_668 (nat_lit 1) ec48127_8529_1_91 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17874000)) ec48127_8529_1_1011

omit g in
theorem ec48127_8529_1_1048 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_716 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5865) ec48127_8529_1_91)) (Nat.mul (nat_lit 5865) ec48127_8529_1_260) :=
  fun (B K : Real) ↦ ec48127_8529_1_722 B K ec48127_8529_1_91 ec48127_8529_1_260 (nat_lit 5865) (ec48127_8529_1_713 B K (nat_lit 1) ec48127_8529_1_91 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12797952)) (ec48127_8529_1_1019 B K))

omit g in
theorem ec48127_8529_1_1065 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_1061 B K H a J i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_1061 B K H a J i) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1061 B K H a J i) (Nat.add k l) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec48127_8529_1_1061 B K H a J i)

omit g in
theorem ec48127_8529_1_1067 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_1061 B K H a J i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_1061 B K H a J i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec48127_8529_1_1061 B K H a J i)

omit g in
theorem ec48127_8529_1_1071 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_1061 B K H a J i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_1061 B K H a J i) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1061 B K H a J i) (Nat.add k l) Bool.true :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec48127_8529_1_1061 B K H a J i)

omit g in
theorem ec48127_8529_1_1076 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_1061 B K H a J i) ec48127_8529_1_91 ec48127_8529_1_508 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_1061 B K H a J i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec48127_8529_1_91) (Nat.mul n ec48127_8529_1_508) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1072 B K H a J i ec48127_8529_1_91 ec48127_8529_1_508

omit g in
theorem ec48127_8529_1_1099 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_1079 B K H a J i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec48127_8529_1_1079 B K H a J i)

omit g in
theorem ec48127_8529_1_1101 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_1078 B K H a J i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec48127_8529_1_1078 B K H a J i)

omit g in
theorem ec48127_8529_1_1150 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3961408123868542474453762048000) ec48127_8529_1_491 (ec48127_8529_1_1075 B K H a J i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec48127_8529_1_720 B K H a J i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_8529_1_491 ec48127_8529_1_383) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1082 B K H a J i ec48127_8529_1_383 (ec48127_8529_1_720 B K H a J i) (ec48127_8529_1_1002 B K H a J i) (ec48127_8529_1_1146 B K H a J i)

omit g in
theorem ec48127_8529_1_1154 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1980704061011934034615163289600) ec48127_8529_1_487 (ec48127_8529_1_1074 B K H a J i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec48127_8529_1_720 B K H a J i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_8529_1_487 ec48127_8529_1_386) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1083 B K H a J i ec48127_8529_1_386 (ec48127_8529_1_720 B K H a J i) (ec48127_8529_1_1003 B K H a J i) (ec48127_8529_1_1145 B K H a J i)

omit g in
theorem ec48127_8529_1_1156 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec48127_8529_1_666 (Nat.add ec48127_8529_1_484 ec48127_8529_1_846) (Bool.or Bool.true Bool.true) :=
  ec48127_8529_1_672 ec48127_8529_1_484 ec48127_8529_1_846 Bool.true Bool.true (ec48127_8529_1_676 ec48127_8529_1_461 Bool.true (nat_lit 12799) (ec48127_8529_1_670 ec48127_8529_1_147 ec48127_8529_1_93 ec48127_8529_1_295 ec48127_8529_1_361 (ec48127_8529_1_784 (nat_lit 69) ec48127_8529_1_1029) (ec48127_8529_1_674 ec48127_8529_1_43 ec48127_8529_1_333 (nat_lit 100) (ec48127_8529_1_669 ec48127_8529_1_54 ec48127_8529_1_43 ec48127_8529_1_389 ec48127_8529_1_926)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 1076) ec48127_8529_1_99 ec48127_8529_1_614 (Nat.add ec48127_8529_1_417 ec48127_8529_1_439) ec48127_8529_1_147 ec48127_8529_1_93 (Nat.mul (nat_lit 69) ec48127_8529_1_165) (Nat.mul (nat_lit 100) ec48127_8529_1_308) (ec48127_8529_1_694 ec48127_8529_1_91 ec48127_8529_1_165 (nat_lit 69) (ec48127_8529_1_687 (nat_lit 1) ec48127_8529_1_91 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec48127_8529_1_995)) (ec48127_8529_1_693 ec48127_8529_1_43 ec48127_8529_1_308 (nat_lit 100) (ec48127_8529_1_692 ec48127_8529_1_68 ec48127_8529_1_43 ec48127_8529_1_510 ec48127_8529_1_690)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec48127_8529_1_689 ec48127_8529_1_417 ec48127_8529_1_439 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec48127_8529_1_689 ec48127_8529_1_147 ec48127_8529_1_402 ec48127_8529_1_247 ec48127_8529_1_300 (ec48127_8529_1_693 ec48127_8529_1_91 ec48127_8529_1_183 (nat_lit 69) (ec48127_8529_1_692 (nat_lit 1) ec48127_8529_1_91 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec48127_8529_1_995)) (ec48127_8529_1_694 ec48127_8529_1_395 ec48127_8529_1_228 (nat_lit 100) (ec48127_8529_1_687 ec48127_8529_1_29 ec48127_8529_1_395 ec48127_8529_1_271 ec48127_8529_1_943)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec48127_8529_1_689 ec48127_8529_1_423 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec48127_8529_1_689 ec48127_8529_1_395 ec48127_8529_1_43 ec48127_8529_1_231 ec48127_8529_1_320 (ec48127_8529_1_692 ec48127_8529_1_29 ec48127_8529_1_395 ec48127_8529_1_271 ec48127_8529_1_943) (ec48127_8529_1_687 ec48127_8529_1_68 ec48127_8529_1_43 ec48127_8529_1_510 ec48127_8529_1_690) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false))))))) (ec48127_8529_1_672 ec48127_8529_1_499 ec48127_8529_1_638 Bool.true Bool.false (ec48127_8529_1_676 ec48127_8529_1_476 Bool.true (nat_lit 99) (ec48127_8529_1_670 ec48127_8529_1_137 ec48127_8529_1_84 ec48127_8529_1_329 ec48127_8529_1_374 (ec48127_8529_1_784 (nat_lit 20493) ec48127_8529_1_1029) (ec48127_8529_1_674 ec48127_8529_1_45 ec48127_8529_1_364 (nat_lit 1280) (ec48127_8529_1_669 ec48127_8529_1_124 ec48127_8529_1_45 ec48127_8529_1_462 ec48127_8529_1_664)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 1382920) ec48127_8529_1_120 ec48127_8529_1_456 (Nat.add ec48127_8529_1_455 ec48127_8529_1_454) ec48127_8529_1_137 ec48127_8529_1_84 (Nat.mul (nat_lit 20493) ec48127_8529_1_167) (Nat.mul (nat_lit 1280) ec48127_8529_1_275) (ec48127_8529_1_550 ec48127_8529_1_91 ec48127_8529_1_167 (nat_lit 20493) (ec48127_8529_1_549 (nat_lit 1) ec48127_8529_1_91 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1382920)) ec48127_8529_1_950)) (ec48127_8529_1_553 ec48127_8529_1_45 ec48127_8529_1_275 (nat_lit 1280) (ec48127_8529_1_546 ec48127_8529_1_36 ec48127_8529_1_45 ec48127_8529_1_258 ec48127_8529_1_881)) (nat_lit 9) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec48127_8529_1_548 ec48127_8529_1_455 ec48127_8529_1_454 Bool.true Bool.false (ec48127_8529_1_552 ec48127_8529_1_435 Bool.true (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec48127_8529_1_548 ec48127_8529_1_137 ec48127_8529_1_81 ec48127_8529_1_251 ec48127_8529_1_335 (ec48127_8529_1_553 ec48127_8529_1_91 ec48127_8529_1_175 (nat_lit 20493) (ec48127_8529_1_546 (nat_lit 1) ec48127_8529_1_91 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1382920)) ec48127_8529_1_950)) (ec48127_8529_1_550 ec48127_8529_1_44 ec48127_8529_1_316 (nat_lit 12800) (ec48127_8529_1_549 ec48127_8529_1_67 ec48127_8529_1_44 ec48127_8529_1_388 ec48127_8529_1_547)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 503944) ec48127_8529_1_127 ec48127_8529_1_615 (Nat.add ec48127_8529_1_441 ec48127_8529_1_469) ec48127_8529_1_137 ec48127_8529_1_81 (Nat.mul (nat_lit 20493) ec48127_8529_1_187) (Nat.mul (nat_lit 12800) ec48127_8529_1_318) (ec48127_8529_1_697 ec48127_8529_1_91 ec48127_8529_1_187 (nat_lit 20493) (ec48127_8529_1_681 (nat_lit 1) ec48127_8529_1_91 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec48127_8529_1_994)) (ec48127_8529_1_696 ec48127_8529_1_44 ec48127_8529_1_318 (nat_lit 12800) (ec48127_8529_1_678 ec48127_8529_1_77 ec48127_8529_1_44 ec48127_8529_1_512 ec48127_8529_1_680)) (nat_lit 1) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec48127_8529_1_685 ec48127_8529_1_441 ec48127_8529_1_469 Bool.true Bool.false (ec48127_8529_1_695 ec48127_8529_1_418 Bool.true (nat_lit 593) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec48127_8529_1_685 ec48127_8529_1_147 ec48127_8529_1_402 ec48127_8529_1_253 ec48127_8529_1_290 (ec48127_8529_1_696 ec48127_8529_1_91 ec48127_8529_1_178 (nat_lit 69) (ec48127_8529_1_678 (nat_lit 1) ec48127_8529_1_91 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec48127_8529_1_994)) (ec48127_8529_1_697 ec48127_8529_1_395 ec48127_8529_1_240 (nat_lit 100) (ec48127_8529_1_681 ec48127_8529_1_18 ec48127_8529_1_395 ec48127_8529_1_237 ec48127_8529_1_944)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1)) (ec48127_8529_1_695 ec48127_8529_1_446 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec48127_8529_1_685 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec48127_8529_1_395) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec48127_8529_1_44) ec48127_8529_1_306 ec48127_8529_1_337 (ec48127_8529_1_696 ec48127_8529_1_395 ec48127_8529_1_222 (nat_lit 594) (ec48127_8529_1_678 ec48127_8529_1_18 ec48127_8529_1_395 ec48127_8529_1_237 ec48127_8529_1_944)) (ec48127_8529_1_697 ec48127_8529_1_44 ec48127_8529_1_325 (nat_lit 256) (ec48127_8529_1_681 ec48127_8529_1_77 ec48127_8529_1_44 ec48127_8529_1_512 ec48127_8529_1_680)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)).1)))))) (ec48127_8529_1_552 ec48127_8529_1_433 Bool.false (nat_lit 12799) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec48127_8529_1_548 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec48127_8529_1_44) ec48127_8529_1_45 ec48127_8529_1_338 ec48127_8529_1_236 (ec48127_8529_1_553 ec48127_8529_1_44 ec48127_8529_1_314 (nat_lit 10) (ec48127_8529_1_546 ec48127_8529_1_67 ec48127_8529_1_44 ec48127_8529_1_388 ec48127_8529_1_547)) (ec48127_8529_1_549 ec48127_8529_1_36 ec48127_8529_1_45 ec48127_8529_1_258 ec48127_8529_1_881) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.false (nat_lit 9765625) (nat_lit 10) (nat_lit 5) (@Eq.refl.{1} Bool Bool.true)))))))) (ec48127_8529_1_676 ec48127_8529_1_619 Bool.false (nat_lit 127999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec48127_8529_1_666 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec48127_8529_1_85 ec48127_8529_1_45) ec48127_8529_1_41 ec48127_8529_1_485 ec48127_8529_1_323 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM ec48127_8529_1_666 ec48127_8529_1_85 ec48127_8529_1_45 ec48127_8529_1_366 ec48127_8529_1_368 (ec48127_8529_1_671 ec48127_8529_1_43 ec48127_8529_1_347 (nat_lit 10) (ec48127_8529_1_668 ec48127_8529_1_54 ec48127_8529_1_43 ec48127_8529_1_389 ec48127_8529_1_926)) (ec48127_8529_1_668 ec48127_8529_1_124 ec48127_8529_1_45 ec48127_8529_1_462 ec48127_8529_1_664)) (ec48127_8529_1_669 ec48127_8529_1_26 ec48127_8529_1_41 ec48127_8529_1_219 ec48127_8529_1_989) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 10000000000) (nat_lit 10) (nat_lit 2) (nat_lit 9765625) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)))))

omit g in
theorem ec48127_8529_1_1159 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 65532000124517700) ec48127_8529_1_488 (ec48127_8529_1_1056 B K H a J i)) (ec48127_8529_1_413 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_8529_1_488 ec48127_8529_1_356) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1060 B K H a J i ec48127_8529_1_356 (ec48127_8529_1_413 B K) (ec48127_8529_1_984 B K J) (ec48127_8529_1_1147 B K H a J i)

omit g in
theorem ec48127_8529_1_1160 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_1061 B K H a J i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48127_8529_1_42 K) (ec48127_8529_1_27 J))) (Nat.add ec48127_8529_1_739 ec48127_8529_1_765) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec48127_8529_1_1061 B K H a J i) (ec48127_8529_1_42 K) (ec48127_8529_1_27 J) ec48127_8529_1_739 ec48127_8529_1_765 (ec48127_8529_1_1064 B K H a J i ec48127_8529_1_432 (ec48127_8529_1_42 K) (ec48127_8529_1_1033 B K J) (ec48127_8529_1_1131 B K H a J i)) (ec48127_8529_1_1064 B K H a J i ec48127_8529_1_451 (ec48127_8529_1_27 J) (ec48127_8529_1_1037 B K J) (ec48127_8529_1_1126 B K H a J i))

omit g in
theorem ec48127_8529_1_1164 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 65532000124517700) ec48127_8529_1_488 (ec48127_8529_1_1056 B K H a J i)) K (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_8529_1_488 ec48127_8529_1_339) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1060 B K H a J i ec48127_8529_1_339 K (ec48127_8529_1_979 B K J) (ec48127_8529_1_1158 B K H a J i)

omit g in
theorem ec48127_8529_1_1165 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 65532000124517700) ec48127_8529_1_488 (ec48127_8529_1_1056 B K H a J i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_8529_1_488 ec48127_8529_1_339) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1064 B K H a J i ec48127_8529_1_339 K (ec48127_8529_1_979 B K J) (ec48127_8529_1_1158 B K H a J i)

omit g in
theorem ec48127_8529_1_1173 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_1061 B K H a J i) (ec48127_8529_1_283 K J) ec48127_8529_1_728 → @Eq.{1} Real (ec48127_8529_1_283 K J) (ec48127_8529_1_144 K J) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1061 B K H a J i) (Nat.add ec48127_8529_1_908 ec48127_8529_1_728) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1065 B K H a J i (ec48127_8529_1_144 K J) (ec48127_8529_1_283 K J) ec48127_8529_1_908 ec48127_8529_1_728 (ec48127_8529_1_1160 B K H a J i)

omit g in
theorem ec48127_8529_1_1174 :
    @LT.lt.{0} Real Real.instLT ec48127_8529_1_149 ec48127_8529_1_97 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 17874000) ec48127_8529_1_174 ec48127_8529_1_582 (Nat.add ec48127_8529_1_484 ec48127_8529_1_846) ec48127_8529_1_149 ec48127_8529_1_97 (Nat.mul (nat_lit 5865) ec48127_8529_1_238) (Nat.mul (nat_lit 256) ec48127_8529_1_322) (ec48127_8529_1_674 ec48127_8529_1_91 ec48127_8529_1_238 (nat_lit 5865) (ec48127_8529_1_669 (nat_lit 1) ec48127_8529_1_91 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17874000)) ec48127_8529_1_1011)) (ec48127_8529_1_671 ec48127_8529_1_41 ec48127_8529_1_322 (nat_lit 256) (ec48127_8529_1_668 ec48127_8529_1_26 ec48127_8529_1_41 ec48127_8529_1_219 ec48127_8529_1_989)) (nat_lit 499) (@Eq.refl.{1} Bool Bool.true) ec48127_8529_1_1156

omit g in
theorem ec48127_8529_1_1178 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_1061 B K H a J i) ec48127_8529_1_151 ec48127_8529_1_535 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_1061 B K H a J i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add K ec48127_8529_1_151) (Nat.add ec48127_8529_1_631 ec48127_8529_1_535) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1069 B K H a J i K ec48127_8529_1_151 ec48127_8529_1_631 ec48127_8529_1_535 (ec48127_8529_1_1164 B K H a J i)

omit g in
theorem ec48127_8529_1_1179 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_1061 B K H a J i) (ec48127_8529_1_42 K) ec48127_8529_1_745 → @Eq.{1} Real (ec48127_8529_1_42 K) K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1061 B K H a J i) (Nat.add ec48127_8529_1_633 ec48127_8529_1_745) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1065 B K H a J i K (ec48127_8529_1_42 K) ec48127_8529_1_633 ec48127_8529_1_745 (ec48127_8529_1_1165 B K H a J i)

omit g in
theorem ec48127_8529_1_1180 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 65532000124517700) ec48127_8529_1_488 (ec48127_8529_1_1056 B K H a J i)) B (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_8529_1_488 ec48127_8529_1_315) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1060 B K H a J i ec48127_8529_1_315 B (ec48127_8529_1_970 K J) (ec48127_8529_1_1166 B K H a J i)

omit g in
theorem ec48127_8529_1_1182 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 65532000124517700) ec48127_8529_1_488 (ec48127_8529_1_1056 B K H a J i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_8529_1_488 ec48127_8529_1_315) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1064 B K H a J i ec48127_8529_1_315 B (ec48127_8529_1_970 K J) (ec48127_8529_1_1166 B K H a J i)

omit g in
theorem ec48127_8529_1_1193 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec48127_8529_1_793 (Nat.add ec48127_8529_1_272 ec48127_8529_1_348) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec48127_8529_1_793 ec48127_8529_1_149 ec48127_8529_1_97 ec48127_8529_1_272 ec48127_8529_1_348 (ec48127_8529_1_800 ec48127_8529_1_91 ec48127_8529_1_204 (nat_lit 5865) (ec48127_8529_1_795 (nat_lit 1) ec48127_8529_1_91 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) ec48127_8529_1_1017)) (ec48127_8529_1_801 ec48127_8529_1_41 ec48127_8529_1_309 (nat_lit 256) (ec48127_8529_1_799 ec48127_8529_1_59 ec48127_8529_1_41 ec48127_8529_1_656 ec48127_8529_1_798)) ec48127_8529_1_1174

omit g in
theorem ec48127_8529_1_1194 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec48127_8529_1_793 ec48127_8529_1_440 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec48127_8529_1_793 (Nat.add ec48127_8529_1_437 ec48127_8529_1_440) (Bool.or Bool.true Bool.false) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec48127_8529_1_793 ec48127_8529_1_437 ec48127_8529_1_440 Bool.true Bool.false ec48127_8529_1_1193

omit g in
theorem ec48127_8529_1_1195 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_1061 B K H a J i) ec48127_8529_1_151 ec48127_8529_1_535 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_1061 B K H a J i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add B ec48127_8529_1_151) (Nat.add ec48127_8529_1_624 ec48127_8529_1_535) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1069 B K H a J i B ec48127_8529_1_151 ec48127_8529_1_624 ec48127_8529_1_535 (ec48127_8529_1_1180 B K H a J i)

omit g in
theorem ec48127_8529_1_1196 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_1061 B K H a J i) K ec48127_8529_1_631 → @LE.le.{0} Real Real.instLE B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1061 B K H a J i) (Nat.add ec48127_8529_1_616 ec48127_8529_1_631) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1068 B K H a J i B K ec48127_8529_1_616 ec48127_8529_1_631 (ec48127_8529_1_1182 B K H a J i)

omit g in
theorem ec48127_8529_1_1198 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 65532000124517700) ec48127_8529_1_488 (ec48127_8529_1_1056 B K H a J i)) ec48127_8529_1_497 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_8529_1_488 ec48127_8529_1_235) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1060 B K H a J i ec48127_8529_1_235 ec48127_8529_1_497 (ec48127_8529_1_914 K J) (ec48127_8529_1_1181 B K H a J i)

omit g in
theorem ec48127_8529_1_1199 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 65532000124517700) ec48127_8529_1_488 (ec48127_8529_1_1056 B K H a J i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec48127_8529_1_497) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_8529_1_488 ec48127_8529_1_235) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1064 B K H a J i ec48127_8529_1_235 ec48127_8529_1_497 (ec48127_8529_1_914 K J) (ec48127_8529_1_1181 B K H a J i)

omit g in
theorem ec48127_8529_1_1202 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1980704061011934034615163289600) ec48127_8529_1_487 (ec48127_8529_1_1074 B K H a J i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec48127_8529_1_207 K J)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_8529_1_487 ec48127_8529_1_304) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1083 B K H a J i ec48127_8529_1_304 (ec48127_8529_1_207 K J) (ec48127_8529_1_862 B K J) (ec48127_8529_1_1191 B K H a J i)

omit g in
theorem ec48127_8529_1_1204 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3961408123868542474453762048000) ec48127_8529_1_491 (ec48127_8529_1_1075 B K H a J i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec48127_8529_1_207 K J)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_8529_1_491 ec48127_8529_1_301) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1082 B K H a J i ec48127_8529_1_301 (ec48127_8529_1_207 K J) (ec48127_8529_1_864 B K J) (ec48127_8529_1_1187 B K H a J i)

omit g in
theorem ec48127_8529_1_1206 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), @LE.le.{0} Real Real.instLE (ec48127_8529_1_373 B K H a i) (ec48127_8529_1_413 B K) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1061 B K H a J i) (Nat.add ec48127_8529_1_780 ec48127_8529_1_649) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1068 B K H a J i (ec48127_8529_1_373 B K H a i) (ec48127_8529_1_413 B K) ec48127_8529_1_780 ec48127_8529_1_649 (ec48127_8529_1_1064 B K H a J i ec48127_8529_1_475 (ec48127_8529_1_373 B K H a i) (ec48127_8529_1_1052 B K H a J i) (ec48127_8529_1_1062 B K H a J i)) (ec48127_8529_1_1159 B K H a J i)

omit g in
theorem ec48127_8529_1_1211 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec48127_8529_1_793 (Nat.add ec48127_8529_1_437 ec48127_8529_1_440) (Bool.or Bool.true Bool.false) :=
  ec48127_8529_1_1194 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec48127_8529_1_793 ec48127_8529_1_420 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec48127_8529_1_793 ec48127_8529_1_41 ec48127_8529_1_519 ec48127_8529_1_293 ec48127_8529_1_223 (ec48127_8529_1_795 ec48127_8529_1_59 ec48127_8529_1_41 ec48127_8529_1_656 ec48127_8529_1_798) (ec48127_8529_1_799 ec48127_8529_1_9 ec48127_8529_1_519 ec48127_8529_1_218 ec48127_8529_1_981) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.false ec48127_8529_1_497 Bool.false (nat_lit 10000000000) (nat_lit 1) ec48127_8529_1_447)))

omit g in
theorem ec48127_8529_1_1214 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_1061 B K H a J i) B ec48127_8529_1_624 → @LE.le.{0} Real Real.instLE ec48127_8529_1_497 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1061 B K H a J i) (Nat.add ec48127_8529_1_610 ec48127_8529_1_624) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1068 B K H a J i ec48127_8529_1_497 B ec48127_8529_1_610 ec48127_8529_1_624 (ec48127_8529_1_1199 B K H a J i)

omit g in
theorem ec48127_8529_1_1215 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 65532000124517700) ec48127_8529_1_488 (ec48127_8529_1_1056 B K H a J i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec48127_8529_1_391 K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_8529_1_488 ec48127_8529_1_203) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1064 B K H a J i ec48127_8529_1_203 (ec48127_8529_1_391 K) (ec48127_8529_1_887 K J) (ec48127_8529_1_1197 B K H a J i)

omit g in
theorem ec48127_8529_1_1217 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 65532000124517700) ec48127_8529_1_488 (ec48127_8529_1_1056 B K H a J i)) (ec48127_8529_1_391 K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_8529_1_488 ec48127_8529_1_203) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1060 B K H a J i ec48127_8529_1_203 (ec48127_8529_1_391 K) (ec48127_8529_1_887 K J) (ec48127_8529_1_1197 B K H a J i)

omit g in
theorem ec48127_8529_1_1218 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3961408123868542474453762048000) ec48127_8529_1_491 (ec48127_8529_1_1075 B K H a J i)) (ec48127_8529_1_310 K J) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_8529_1_491 ec48127_8529_1_267) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1085 B K H a J i ec48127_8529_1_267 (ec48127_8529_1_310 K J) (ec48127_8529_1_792 B K) (ec48127_8529_1_1201 B K H a J i)

omit g in
theorem ec48127_8529_1_1220 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1980704061011934034615163289600) ec48127_8529_1_487 (ec48127_8529_1_1074 B K H a J i)) (ec48127_8529_1_310 K J) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_8529_1_487 ec48127_8529_1_254) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1077 B K H a J i ec48127_8529_1_254 (ec48127_8529_1_310 K J) (ec48127_8529_1_797 B K) (ec48127_8529_1_1205 B K H a J i)

omit g in
theorem ec48127_8529_1_1230 :
    @LT.lt.{0} Real Real.instLT ec48127_8529_1_149 ec48127_8529_1_544 :=
  ec48127_8529_1_201 ec48127_8529_1_762 ec48127_8529_1_673 ec48127_8529_1_149 ec48127_8529_1_544 ec48127_8529_1_263 ec48127_8529_1_328 (ec48127_8529_1_801 ec48127_8529_1_91 ec48127_8529_1_186 (nat_lit 5865) (ec48127_8529_1_799 (nat_lit 1) ec48127_8529_1_91 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) ec48127_8529_1_1017)) (ec48127_8529_1_800 ec48127_8529_1_519 ec48127_8529_1_259 (nat_lit 256) (ec48127_8529_1_795 ec48127_8529_1_9 ec48127_8529_1_519 ec48127_8529_1_218 ec48127_8529_1_981)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) ec48127_8529_1_1211

omit g in
theorem ec48127_8529_1_1232 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 65532000124517700) ec48127_8529_1_488 (ec48127_8529_1_1056 B K H a J i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec48127_8529_1_395) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_8529_1_488 ec48127_8529_1_104) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1064 B K H a J i ec48127_8529_1_104 ec48127_8529_1_395 (ec48127_8529_1_812 K J) (ec48127_8529_1_1216 B K H a J i)

omit g in
theorem ec48127_8529_1_1234 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_1061 B K H a J i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec48127_8529_1_30 K)) ec48127_8529_1_701 → @Eq.{1} Real (ec48127_8529_1_391 K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec48127_8529_1_30 K)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1061 B K H a J i) (Nat.add ec48127_8529_1_595 ec48127_8529_1_701) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1073 B K H a J i (ec48127_8529_1_391 K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec48127_8529_1_30 K)) ec48127_8529_1_595 ec48127_8529_1_701 (ec48127_8529_1_1215 B K H a J i)

omit g in
theorem ec48127_8529_1_1235 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_1061 B K H a J i) (ec48127_8529_1_27 J) ec48127_8529_1_761 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_1061 B K H a J i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48127_8529_1_391 K) (ec48127_8529_1_27 J)) (Nat.add ec48127_8529_1_591 ec48127_8529_1_761) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1069 B K H a J i (ec48127_8529_1_391 K) (ec48127_8529_1_27 J) ec48127_8529_1_591 ec48127_8529_1_761 (ec48127_8529_1_1217 B K H a J i)

omit g in
theorem ec48127_8529_1_1246 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_1061 B K H a J i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec48127_8529_1_395)) (Nat.mul (nat_lit 100) ec48127_8529_1_575) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1067 B K H a J i ec48127_8529_1_395 ec48127_8529_1_575 (nat_lit 100) (ec48127_8529_1_1232 B K H a J i)

omit g in
theorem ec48127_8529_1_1247 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 65532000124517700) ec48127_8529_1_488 (ec48127_8529_1_1056 B K H a J i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec48127_8529_1_443 K J)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_8529_1_488 ec48127_8529_1_49) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1064 B K H a J i ec48127_8529_1_49 (ec48127_8529_1_443 K J) (ec48127_8529_1_611 K J) (ec48127_8529_1_1231 B K H a J i)

omit g in
theorem ec48127_8529_1_1249 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 65532000124517700) ec48127_8529_1_488 (ec48127_8529_1_1056 B K H a J i)) (ec48127_8529_1_443 K J) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_8529_1_488 ec48127_8529_1_49) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1060 B K H a J i ec48127_8529_1_49 (ec48127_8529_1_443 K J) (ec48127_8529_1_611 K J) (ec48127_8529_1_1231 B K H a J i)

omit g in
theorem ec48127_8529_1_1260 :
    ∀ (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_789 B) (Nat.add ec48127_8529_1_272 ec48127_8529_1_348) Bool.true :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec48127_8529_1_789 B) ec48127_8529_1_149 ec48127_8529_1_544 ec48127_8529_1_272 ec48127_8529_1_348 (ec48127_8529_1_791 B ec48127_8529_1_91 ec48127_8529_1_204 (nat_lit 5865) (ec48127_8529_1_785 B (nat_lit 1) ec48127_8529_1_91 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) (ec48127_8529_1_1008 B))) (ec48127_8529_1_794 B ec48127_8529_1_519 ec48127_8529_1_309 (nat_lit 256) (ec48127_8529_1_786 B ec48127_8529_1_59 ec48127_8529_1_519 (ec48127_8529_1_380 B) (ec48127_8529_1_790 B))) ec48127_8529_1_1230

omit g in
theorem ec48127_8529_1_1265 :
    ∀ (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_789 B) ec48127_8529_1_440 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_789 B) (Nat.add ec48127_8529_1_437 ec48127_8529_1_440) (Bool.or Bool.true Bool.false) :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec48127_8529_1_789 B) ec48127_8529_1_437 ec48127_8529_1_440 Bool.true Bool.false (ec48127_8529_1_1260 B)

omit g in
theorem ec48127_8529_1_1268 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 65532000124517700) ec48127_8529_1_488 (ec48127_8529_1_1056 B K H a J i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec48127_8529_1_464 K J)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_8529_1_488 ec48127_8529_1_35) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1064 B K H a J i ec48127_8529_1_35 (ec48127_8529_1_464 K J) ec48127_8529_1_256 (ec48127_8529_1_1248 B K H a J i)

omit g in
theorem ec48127_8529_1_1270 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 65532000124517700) ec48127_8529_1_488 (ec48127_8529_1_1056 B K H a J i) ec48127_8529_1_35 ec48127_8529_1_256 :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1063 B K H a J i ec48127_8529_1_35 (ec48127_8529_1_464 K J) ec48127_8529_1_256 (ec48127_8529_1_1248 B K H a J i)

omit g in
theorem ec48127_8529_1_1271 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_1061 B K H a J i) ec48127_8529_1_136 ec48127_8529_1_528 → @LT.lt.{0} Real Real.instLT ec48127_8529_1_402 ec48127_8529_1_136 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1061 B K H a J i) (Nat.add ec48127_8529_1_596 ec48127_8529_1_528) Bool.true :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1071 B K H a J i ec48127_8529_1_402 ec48127_8529_1_136 ec48127_8529_1_596 ec48127_8529_1_528 (ec48127_8529_1_1246 B K H a J i)

omit g in
theorem ec48127_8529_1_1279 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_1061 B K H a J i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48127_8529_1_391 K) (ec48127_8529_1_27 J)) ec48127_8529_1_886 → @Eq.{1} Real (ec48127_8529_1_443 K J) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48127_8529_1_391 K) (ec48127_8529_1_27 J)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1061 B K H a J i) (Nat.add ec48127_8529_1_560 ec48127_8529_1_886) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1073 B K H a J i (ec48127_8529_1_443 K J) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48127_8529_1_391 K) (ec48127_8529_1_27 J)) ec48127_8529_1_560 ec48127_8529_1_886 (ec48127_8529_1_1247 B K H a J i)

omit g in
theorem ec48127_8529_1_1286 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 65532000124517700) ec48127_8529_1_488 (ec48127_8529_1_1056 B K H a J i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec48127_8529_1_91) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_8529_1_488 (nat_lit 1)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1064 B K H a J i (nat_lit 1) ec48127_8529_1_91 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 65532000124517700)) (ec48127_8529_1_1270 B K H a J i)

omit g in
theorem ec48127_8529_1_1287 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 65532000124517700) ec48127_8529_1_488 (ec48127_8529_1_1056 B K H a J i)) ec48127_8529_1_91 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_8529_1_488 (nat_lit 1)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1060 B K H a J i (nat_lit 1) ec48127_8529_1_91 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 65532000124517700)) (ec48127_8529_1_1270 B K H a J i)

omit g in
theorem ec48127_8529_1_1289 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_1061 B K H a J i) (ec48127_8529_1_443 K J) ec48127_8529_1_561 → @Eq.{1} Real (ec48127_8529_1_464 K J) (ec48127_8529_1_443 K J) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1061 B K H a J i) (Nat.add ec48127_8529_1_524 ec48127_8529_1_561) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1073 B K H a J i (ec48127_8529_1_464 K J) (ec48127_8529_1_443 K J) ec48127_8529_1_524 ec48127_8529_1_561 (ec48127_8529_1_1268 B K H a J i)

omit g in
theorem ec48127_8529_1_1300 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_1061 B K H a J i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec48127_8529_1_91) (Nat.mul (nat_lit 70) ec48127_8529_1_508) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1076 B K H a J i (nat_lit 70) (ec48127_8529_1_1287 B K H a J i)

omit g in
theorem ec48127_8529_1_1301 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_1061 B K H a J i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec48127_8529_1_91) (Nat.mul (nat_lit 1048576) ec48127_8529_1_508) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1076 B K H a J i (nat_lit 1048576) (ec48127_8529_1_1287 B K H a J i)

omit g in
theorem ec48127_8529_1_1302 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_1061 B K H a J i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000000000) ec48127_8529_1_91)) (Nat.mul (nat_lit 10000000000) ec48127_8529_1_511) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1067 B K H a J i ec48127_8529_1_91 ec48127_8529_1_511 (nat_lit 10000000000) (ec48127_8529_1_1286 B K H a J i)

omit g in
theorem ec48127_8529_1_1303 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), @Eq.{1} Real (ec48127_8529_1_42 K) K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1061 B K H a J i) (Nat.add ec48127_8529_1_633 ec48127_8529_1_745) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1179 B K H a J i (ec48127_8529_1_1060 B K H a J i ec48127_8529_1_432 (ec48127_8529_1_42 K) (ec48127_8529_1_1033 B K J) (ec48127_8529_1_1131 B K H a J i))

omit g in
theorem ec48127_8529_1_1304 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1061 B K H a J i) (Nat.add ec48127_8529_1_633 ec48127_8529_1_745) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1303 B K H a J i (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false K).2

omit g in
theorem ec48127_8529_1_1315 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), @Eq.{1} Real (ec48127_8529_1_283 K J) (ec48127_8529_1_144 K J) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1061 B K H a J i) (Nat.add ec48127_8529_1_908 ec48127_8529_1_728) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1173 B K H a J i (ec48127_8529_1_1060 B K H a J i ec48127_8529_1_424 (ec48127_8529_1_283 K J) (ec48127_8529_1_1023 B K J) (ec48127_8529_1_1134 B K H a J i))

omit g in
theorem ec48127_8529_1_1316 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J → ∀ (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1061 B K H a J i) (Nat.add ec48127_8529_1_908 ec48127_8529_1_728) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (hJ : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1315 B K H a J i (ec48127_8529_1_453 K J hJ)

omit g in
theorem ec48127_8529_1_1317 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec48127_8529_1_91 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1061 B K H a J i) (Nat.add (nat_lit 0) ec48127_8529_1_508) Bool.true :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1071 B K H a J i OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec48127_8529_1_91 (nat_lit 0) ec48127_8529_1_508 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec48127_8529_1_1061 B K H a J i)) (ec48127_8529_1_1287 B K H a J i)

omit g in
theorem ec48127_8529_1_1318 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1061 B K H a J i) (Nat.add (nat_lit 0) ec48127_8529_1_508) Bool.true :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1317 B K H a J i OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

omit g in
theorem ec48127_8529_1_1320 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_1061 B K H a J i) ec48127_8529_1_497 ec48127_8529_1_613 → @Eq.{1} Real ec48127_8529_1_497 ec48127_8529_1_156 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1061 B K H a J i) (Nat.add ec48127_8529_1_525 ec48127_8529_1_613) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1065 B K H a J i ec48127_8529_1_156 ec48127_8529_1_497 ec48127_8529_1_525 ec48127_8529_1_613 (ec48127_8529_1_1302 B K H a J i)

omit g in
theorem ec48127_8529_1_1335 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_1061 B K H a J i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48127_8529_1_391 K) (ec48127_8529_1_27 J)) (Nat.add ec48127_8529_1_591 ec48127_8529_1_761) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1235 B K H a J i (ec48127_8529_1_1060 B K H a J i ec48127_8529_1_451 (ec48127_8529_1_27 J) (ec48127_8529_1_1037 B K J) (ec48127_8529_1_1126 B K H a J i))

omit g in
theorem ec48127_8529_1_1384 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), @LE.le.{0} Real Real.instLE B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1061 B K H a J i) (Nat.add ec48127_8529_1_616 ec48127_8529_1_631) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1196 B K H a J i (ec48127_8529_1_1164 B K H a J i)

omit g in
theorem ec48127_8529_1_1385 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1061 B K H a J i) (Nat.add ec48127_8529_1_616 ec48127_8529_1_631) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1384 B K H a J i (ec48127_8529_1_74 B K H g)

omit g in
theorem ec48127_8529_1_1392 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), @LE.le.{0} Real Real.instLE ec48127_8529_1_497 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1061 B K H a J i) (Nat.add ec48127_8529_1_610 ec48127_8529_1_624) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1214 B K H a J i (ec48127_8529_1_1180 B K H a J i)

omit g in
theorem ec48127_8529_1_1393 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1061 B K H a J i) (Nat.add ec48127_8529_1_610 ec48127_8529_1_624) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1392 B K H a J i (ec48127_8529_1_66 B K H g)

omit g in
theorem ec48127_8529_1_1411 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_1061 B K H a J i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add K ec48127_8529_1_151) (Nat.add ec48127_8529_1_631 ec48127_8529_1_535) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1178 B K H a J i (ec48127_8529_1_1301 B K H a J i)

omit g in
theorem ec48127_8529_1_1413 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_1061 B K H a J i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add B ec48127_8529_1_151) (Nat.add ec48127_8529_1_624 ec48127_8529_1_535) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1195 B K H a J i (ec48127_8529_1_1301 B K H a J i)

omit g in
theorem ec48127_8529_1_1421 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), @Eq.{1} Real ec48127_8529_1_497 ec48127_8529_1_156 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1061 B K H a J i) (Nat.add ec48127_8529_1_525 ec48127_8529_1_613) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1320 B K H a J i (ec48127_8529_1_1198 B K H a J i)

omit g in
theorem ec48127_8529_1_1423 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1061 B K H a J i) (Nat.add ec48127_8529_1_525 ec48127_8529_1_613) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1421 B K H a J i ec48127_8529_1_802

omit g in
theorem ec48127_8529_1_1429 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), @Eq.{1} Real (ec48127_8529_1_464 K J) (ec48127_8529_1_443 K J) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1061 B K H a J i) (Nat.add ec48127_8529_1_524 ec48127_8529_1_561) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1289 B K H a J i (ec48127_8529_1_1249 B K H a J i)

omit g in
theorem ec48127_8529_1_1430 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1061 B K H a J i) (Nat.add ec48127_8529_1_524 ec48127_8529_1_561) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1429 B K H a J i (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec48127_8529_1_445 K J) (ec48127_8529_1_426 K J) (ec48127_8529_1_436 K J).2)

omit g in
theorem ec48127_8529_1_1438 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), @LT.lt.{0} Real Real.instLT ec48127_8529_1_402 ec48127_8529_1_136 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1061 B K H a J i) (Nat.add ec48127_8529_1_596 ec48127_8529_1_528) Bool.true :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1271 B K H a J i (ec48127_8529_1_1300 B K H a J i)

omit g in
theorem ec48127_8529_1_1439 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1061 B K H a J i) (Nat.add ec48127_8529_1_596 ec48127_8529_1_528) Bool.true :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1438 B K H a J i OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2

omit g in
theorem ec48127_8529_1_1445 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), @Eq.{1} Real (ec48127_8529_1_443 K J) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48127_8529_1_391 K) (ec48127_8529_1_27 J)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1061 B K H a J i) (Nat.add ec48127_8529_1_560 ec48127_8529_1_886) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1279 B K H a J i (ec48127_8529_1_1335 B K H a J i)

omit g in
theorem ec48127_8529_1_1462 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), @LT.lt.{0} Real Real.instLT (ec48127_8529_1_76 B) (ec48127_8529_1_211 B) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1061 B K H a J i) (Nat.add ec48127_8529_1_730 ec48127_8529_1_844) Bool.true :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1071 B K H a J i (ec48127_8529_1_76 B) (ec48127_8529_1_211 B) ec48127_8529_1_730 ec48127_8529_1_844 (ec48127_8529_1_1067 B K H a J i (ec48127_8529_1_6 B) ec48127_8529_1_710 (nat_lit 65536) (ec48127_8529_1_1064 B K H a J i ec48127_8529_1_407 (ec48127_8529_1_6 B) (ec48127_8529_1_1015 B K J) (ec48127_8529_1_1137 B K H a J i))) (ec48127_8529_1_1413 B K H a J i)

omit g in
theorem ec48127_8529_1_1463 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), @LT.lt.{0} Real Real.instLT (ec48127_8529_1_51 K) (ec48127_8529_1_215 K) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1061 B K H a J i) (Nat.add ec48127_8529_1_708 ec48127_8529_1_851) Bool.true :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1071 B K H a J i (ec48127_8529_1_51 K) (ec48127_8529_1_215 K) ec48127_8529_1_708 ec48127_8529_1_851 (ec48127_8529_1_1067 B K H a J i (ec48127_8529_1_30 K) ec48127_8529_1_679 (nat_lit 65536) (ec48127_8529_1_1064 B K H a J i ec48127_8529_1_397 (ec48127_8529_1_30 K) (ec48127_8529_1_1009 B K J) (ec48127_8529_1_1140 B K H a J i))) (ec48127_8529_1_1411 B K H a J i)

omit g in
theorem ec48127_8529_1_1582 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), And (@LE.le.{0} Real Real.instLE (ec48127_8529_1_398 B K) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec48127_8529_1_707 B K H a J i) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec48127_8529_1_398 B K) (ec48127_8529_1_707 B K H a J i)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec48127_8529_1_398 B K) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec48127_8529_1_707 B K H a J i) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec48127_8529_1_398 B K) (ec48127_8529_1_707 B K H a J i))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec48127_8529_1_398 B K) → @LE.le.{0} Real Real.instLE (ec48127_8529_1_398 B K) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec48127_8529_1_398 B K) (ec48127_8529_1_707 B K H a J i)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec48127_8529_1_707 B K H a J i) → @LE.le.{0} Real Real.instLE (ec48127_8529_1_707 B K H a J i) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec48127_8529_1_398 B K) (ec48127_8529_1_707 B K H a J i)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec48127_8529_1_398 B K) (ec48127_8529_1_707 B K H a J i)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec48127_8529_1_398 B K) (ec48127_8529_1_707 B K H a J i))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec48127_8529_1_398 B K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec48127_8529_1_707 B K H a J i)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec48127_8529_1_398 B K) (ec48127_8529_1_707 B K H a J i)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec48127_8529_1_398 B K) (ec48127_8529_1_707 B K H a J i))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec48127_8529_1_398 B K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec48127_8529_1_707 B K H a J i)))))))) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_835 B K H a J i

omit g in
theorem ec48127_8529_1_1584 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), Not (@LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec48127_8529_1_840 B K H a J i) (ec48127_8529_1_229 K J)) → @LT.lt.{0} Real Real.instLT (ec48127_8529_1_1573 K J) (ec48127_8529_1_1578 B K H a J i) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (h : Not (@LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec48127_8529_1_840 B K H a J i) (ec48127_8529_1_229 K J))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec48127_8529_1_1578 B K H a J i) (ec48127_8529_1_1573 K J) h

omit g in
theorem ec48127_8529_1_1585 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), Not (@LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec48127_8529_1_840 B K H a J i) (ec48127_8529_1_229 K J)) → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec48127_8529_1_1573 K J)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec48127_8529_1_1578 B K H a J i)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (h : Not (@LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec48127_8529_1_840 B K H a J i) (ec48127_8529_1_229 K J))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.false (ec48127_8529_1_1573 K J) (ec48127_8529_1_1578 B K H a J i) (ec48127_8529_1_1584 B K H a J i h) (ec48127_8529_1_1572 K J)

omit g in
theorem ec48127_8529_1_1586 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), Not (@LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec48127_8529_1_840 B K H a J i) (ec48127_8529_1_229 K J)) → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec48127_8529_1_1578 B K H a J i) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (h : Not (@LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec48127_8529_1_840 B K H a J i) (ec48127_8529_1_229 K J))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec48127_8529_1_1573 K J) (ec48127_8529_1_1578 B K H a J i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec48127_8529_1_1573 K J) (ec48127_8529_1_1572 K J)) (ec48127_8529_1_1584 B K H a J i h)

omit g in
theorem ec48127_8529_1_1587 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), Not (@LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec48127_8529_1_840 B K H a J i) (ec48127_8529_1_229 K J)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec48127_8529_1_398 B K) (ec48127_8529_1_707 B K H a J i))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec48127_8529_1_398 B K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec48127_8529_1_707 B K H a J i))) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (h : Not (@LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec48127_8529_1_840 B K H a J i) (ec48127_8529_1_229 K J))) ↦ (ec48127_8529_1_1582 B K H a J i).2.2.2.2.1 (ec48127_8529_1_1586 B K H a J i h)

omit g in
@[reducible] noncomputable def ec48127_9062_1_3 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49992) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_9062_1_5 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 572520) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_9062_1_6 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_9062_1_7 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_9062_1_8 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_9062_1_11 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_9062_1_12 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_9062_1_15 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_9062_1_16 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_9062_1_19 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32767000058982200) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_9062_1_21 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7891867750444299252918091980800) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_9062_1_22 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_9062_1_26 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_9062_1_29 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_9062_1_32 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1036) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_9062_1_35 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 30948028745486219909726182400) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_9062_1_43 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1036) ec48127_9062_1_32

omit g in
@[reducible] noncomputable def ec48127_9062_1_44 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49992) ec48127_9062_1_3

omit g in
@[reducible] noncomputable def ec48127_9062_1_47 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 30948028745486219909726182400) ec48127_9062_1_35

omit g in
@[reducible] noncomputable def ec48127_9062_1_48 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32767000058982200) ec48127_9062_1_19

omit g in
@[reducible] noncomputable def ec48127_9062_1_50 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec48127_9062_1_22

omit g in
@[reducible] noncomputable def ec48127_9062_1_56 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 572520) ec48127_9062_1_5

omit g in
@[reducible] noncomputable def ec48127_9062_1_57 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) ec48127_9062_1_12

omit g in
@[reducible] noncomputable def ec48127_9062_1_58 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) ec48127_9062_1_8

omit g in
@[reducible] noncomputable def ec48127_9062_1_60 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec48127_9062_1_16

omit g in
@[reducible] noncomputable def ec48127_9062_1_61 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec48127_9062_1_29

omit g in
@[reducible] noncomputable def ec48127_9062_1_63 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec48127_9062_1_11

omit g in
@[reducible] noncomputable def ec48127_9062_1_64 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec48127_9062_1_26

omit g in
@[reducible] noncomputable def ec48127_9062_1_69 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec48127_9062_1_15 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec48127_9062_1_15) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) ec48127_9062_1_15

omit g in
@[reducible] noncomputable def ec48127_9062_1_70 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec48127_9062_1_7

omit g in
@[reducible] noncomputable def ec48127_9062_1_71 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec48127_9062_1_6

omit g in
@[reducible] noncomputable def ec48127_9062_1_72 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7891867750444299252918091980800) ec48127_9062_1_21

omit g in
@[reducible] noncomputable def ec48127_9062_1_73 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec48127_9062_1_15

omit g in
@[reducible] noncomputable def ec48127_9062_1_90 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32767000058982200) ec48127_9062_1_48

omit g in
@[reducible] noncomputable def ec48127_9062_1_91 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) ec48127_9062_1_58

omit g in
@[reducible] noncomputable def ec48127_9062_1_92 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec48127_9062_1_73 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec48127_9062_1_73) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) ec48127_9062_1_73

omit g in
@[reducible] noncomputable def ec48127_9062_1_93 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec48127_9062_1_73

omit g in
@[reducible] noncomputable def ec48127_9062_1_96 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec48127_9062_1_50

omit g in
@[reducible] noncomputable def ec48127_9062_1_99 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49992) ec48127_9062_1_44

omit g in
@[reducible] noncomputable def ec48127_9062_1_100 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) ec48127_9062_1_57

omit g in
@[reducible] noncomputable def ec48127_9062_1_101 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1036) ec48127_9062_1_43

omit g in
@[reducible] noncomputable def ec48127_9062_1_102 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec48127_9062_1_64

omit g in
@[reducible] noncomputable def ec48127_9062_1_103 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 572520) ec48127_9062_1_56

omit g in
@[reducible] noncomputable def ec48127_9062_1_104 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 30948028745486219909726182400) ec48127_9062_1_47

omit g in
@[reducible] noncomputable def ec48127_9062_1_105 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7891867750444299252918091980800) ec48127_9062_1_72

omit g in
@[reducible] noncomputable def ec48127_9062_1_106 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec48127_9062_1_63

omit g in
@[reducible] noncomputable def ec48127_9062_1_109 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec48127_9062_1_70

omit g in
@[reducible] noncomputable def ec48127_9062_1_110 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec48127_9062_1_60

omit g in
@[reducible] noncomputable def ec48127_9062_1_135 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_9062_1_93

omit g in
@[reducible] noncomputable def ec48127_9062_1_139 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec48127_9062_1_96

omit g in
@[reducible] noncomputable def ec48127_9062_1_141 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec48127_9062_1_93 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec48127_9062_1_93

omit g in
@[reducible] noncomputable def ec48127_9062_1_144 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1036) ec48127_9062_1_101

omit g in
@[reducible] noncomputable def ec48127_9062_1_147 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) ec48127_9062_1_100

omit g in
@[reducible] noncomputable def ec48127_9062_1_151 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 30948028745486219909726182400) ec48127_9062_1_104

omit g in
@[reducible] noncomputable def ec48127_9062_1_152 :
    Nat :=
  ec48127_9062_1_135 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_9062_1_157 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32767000058982200) ec48127_9062_1_90

omit g in
@[reducible] noncomputable def ec48127_9062_1_168 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7891867750444299252918091980800) ec48127_9062_1_105

omit g in
@[reducible] noncomputable def ec48127_9062_1_169 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 572520) ec48127_9062_1_103

omit g in
@[reducible] noncomputable def ec48127_9062_1_180 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec48127_9062_1_73 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec48127_9062_1_73) :=
  fun (B : Real) ↦ ec48127_9062_1_92 (ec48127_9062_1_4 B)

omit g in
@[reducible] noncomputable def ec48127_9062_1_181 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 30948028745486219909726182400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 30948028745486219909726182400) (nat_lit 1)) :=
  fun (K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 30948028745486219909726182400) (nat_lit 1) (ec48127_9062_1_53 K) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 30948028745486219909726182400))

omit g in
@[reducible] noncomputable def ec48127_9062_1_182 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_9062_1_139

omit g in
@[reducible] noncomputable def ec48127_9062_1_183 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_9062_1_139

omit g in
@[reducible] noncomputable def ec48127_9062_1_185 :
    Nat :=
  ec48127_9062_1_183 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_9062_1_186 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) (nat_lit 1) ec48127_9062_1_78 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680))

omit g in
@[reducible] noncomputable def ec48127_9062_1_187 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7891867750444299252918091980800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7891867750444299252918091980800) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7891867750444299252918091980800) (nat_lit 1) ec48127_9062_1_78 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7891867750444299252918091980800))

omit g in
@[reducible] noncomputable def ec48127_9062_1_188 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 30948028745486219909726182400) ec48127_9062_1_151

omit g in
@[reducible] noncomputable def ec48127_9062_1_194 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) (nat_lit 1) ec48127_9062_1_78 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508))

omit g in
@[reducible] noncomputable def ec48127_9062_1_196 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 572520) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 572520) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 572520) (nat_lit 1) ec48127_9062_1_78 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 572520))

omit g in
@[reducible] noncomputable def ec48127_9062_1_199 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) (nat_lit 1) ec48127_9062_1_78 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1382920))

omit g in
@[reducible] noncomputable def ec48127_9062_1_201 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32767000058982200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32767000058982200) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32767000058982200) (nat_lit 1) ec48127_9062_1_78 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 32767000058982200))

omit g in
@[reducible] noncomputable def ec48127_9062_1_205 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) (nat_lit 1) ec48127_9062_1_78 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944))

omit g in
@[reducible] noncomputable def ec48127_9062_1_207 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32767000058982200) ec48127_9062_1_157

omit g in
@[reducible] noncomputable def ec48127_9062_1_213 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) (nat_lit 1) ec48127_9062_1_78 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004))

omit g in
@[reducible] noncomputable def ec48127_9062_1_214 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 49992) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49992) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 49992) (nat_lit 1) ec48127_9062_1_78 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 49992))

omit g in
@[reducible] noncomputable def ec48127_9062_1_215 :
    Nat :=
  ec48127_9062_1_182 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_9062_1_216 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7891867750444299252918091980800) ec48127_9062_1_168

omit g in
@[reducible] noncomputable def ec48127_9062_1_221 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) (nat_lit 1) ec48127_9062_1_78 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17874000))

omit g in
@[reducible] noncomputable def ec48127_9062_1_224 :
    Nat :=
  ec48127_9062_1_135 ec48127_9062_1_15

omit g in
@[reducible] noncomputable def ec48127_9062_1_230 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) (nat_lit 1) ec48127_9062_1_78 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076))

omit g in
@[reducible] noncomputable def ec48127_9062_1_248 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32767000058982200) ec48127_9062_1_207

omit g in
@[reducible] noncomputable def ec48127_9062_1_255 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7891867750444299252918091980800) ec48127_9062_1_216

omit g in
@[reducible] noncomputable def ec48127_9062_1_262 :
    Nat :=
  Nat.add (nat_lit 0) ec48127_9062_1_215

omit g in
@[reducible] noncomputable def ec48127_9062_1_273 :
    Nat :=
  ec48127_9062_1_183 ec48127_9062_1_22

omit g in
@[reducible] noncomputable def ec48127_9062_1_274 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 30948028745486219909726182400) ec48127_9062_1_188

omit g in
@[reducible] noncomputable def ec48127_9062_1_293 :
    Nat :=
  ec48127_9062_1_183 ec48127_9062_1_50

omit g in
@[reducible] noncomputable def ec48127_9062_1_297 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 30948028745486219909726182400) ec48127_9062_1_274

omit g in
@[reducible] noncomputable def ec48127_9062_1_298 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32767000058982200) ec48127_9062_1_248

omit g in
@[reducible] noncomputable def ec48127_9062_1_301 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7891867750444299252918091980800) ec48127_9062_1_255

omit g in
@[reducible] noncomputable def ec48127_9062_1_304 :
    Nat :=
  ec48127_9062_1_182 ec48127_9062_1_50

omit g in
@[reducible] noncomputable def ec48127_9062_1_309 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (K J : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) (ec48127_9062_1_203 K J) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

omit g in
@[reducible] noncomputable def ec48127_9062_1_310 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)) :=
  fun (K J : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) (nat_lit 1) (ec48127_9062_1_203 K J) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20))

omit g in
@[reducible] noncomputable def ec48127_9062_1_311 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)) :=
  fun (K J : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) (nat_lit 1) (ec48127_9062_1_203 K J) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16))

omit g in
@[reducible] noncomputable def ec48127_9062_1_315 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7891867750444299252918091980800) ec48127_9062_1_301

omit g in
@[reducible] noncomputable def ec48127_9062_1_319 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32767000058982200) ec48127_9062_1_298

omit g in
@[reducible] noncomputable def ec48127_9062_1_321 :
    Nat :=
  ec48127_9062_1_182 ec48127_9062_1_96

omit g in
@[reducible] noncomputable def ec48127_9062_1_325 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 30948028745486219909726182400) ec48127_9062_1_297

omit g in
@[reducible] noncomputable def ec48127_9062_1_326 :
    Nat :=
  ec48127_9062_1_183 ec48127_9062_1_96

omit g in
@[reducible] noncomputable def ec48127_9062_1_338 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 30948028745486219909726182400) ec48127_9062_1_325

omit g in
@[reducible] noncomputable def ec48127_9062_1_341 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7891867750444299252918091980800) ec48127_9062_1_315

omit g in
@[reducible] noncomputable def ec48127_9062_1_343 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec48127_9062_1_15) :=
  fun (K : Real) ↦ ec48127_9062_1_69 (ec48127_9062_1_0 K) ec48127_9062_1_194

omit g in
@[reducible] noncomputable def ec48127_9062_1_345 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32767000058982200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32767000058982200) ec48127_9062_1_19) :=
  fun (J : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32767000058982200) ec48127_9062_1_19 (ec48127_9062_1_34 J) ec48127_9062_1_201

omit g in
@[reducible] noncomputable def ec48127_9062_1_346 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32767000058982200) ec48127_9062_1_319

omit g in
@[reducible] noncomputable def ec48127_9062_1_352 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) ec48127_9062_1_12) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) ec48127_9062_1_12 ec48127_9062_1_40 ec48127_9062_1_221

omit g in
@[reducible] noncomputable def ec48127_9062_1_353 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec48127_9062_1_15) :=
  ec48127_9062_1_69 ec48127_9062_1_40 ec48127_9062_1_194

omit g in
@[reducible] noncomputable def ec48127_9062_1_355 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) ec48127_9062_1_8) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) ec48127_9062_1_8 ec48127_9062_1_37 ec48127_9062_1_199

omit g in
@[reducible] noncomputable def ec48127_9062_1_356 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec48127_9062_1_16) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) ec48127_9062_1_16 ec48127_9062_1_42 ec48127_9062_1_230

omit g in
@[reducible] noncomputable def ec48127_9062_1_358 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 30948028745486219909726182400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 30948028745486219909726182400) ec48127_9062_1_35) :=
  fun (K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 30948028745486219909726182400) ec48127_9062_1_35 ec48127_9062_1_78 (ec48127_9062_1_181 K)

omit g in
@[reducible] noncomputable def ec48127_9062_1_360 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32767000058982200) ec48127_9062_1_346

omit g in
@[reducible] noncomputable def ec48127_9062_1_366 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7891867750444299252918091980800) ec48127_9062_1_341

omit g in
@[reducible] noncomputable def ec48127_9062_1_369 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32767000058982200) ec48127_9062_1_360

omit g in
@[reducible] noncomputable def ec48127_9062_1_374 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7891867750444299252918091980800) ec48127_9062_1_366

omit g in
@[reducible] noncomputable def ec48127_9062_1_381 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 572520) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 572520) ec48127_9062_1_5) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 572520) ec48127_9062_1_5 ec48127_9062_1_131 ec48127_9062_1_196

omit g in
@[reducible] noncomputable def ec48127_9062_1_397 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7891867750444299252918091980800) ec48127_9062_1_374

omit g in
@[reducible] noncomputable def ec48127_9062_1_404 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7891867750444299252918091980800) ec48127_9062_1_397

omit g in
@[reducible] noncomputable def ec48127_9062_1_415 :
    Nat :=
  Nat.add ec48127_9062_1_293 ec48127_9062_1_185

omit g in
@[reducible] noncomputable def ec48127_9062_1_430 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec48127_9062_1_73) :=
  fun (B K : Real) ↦ ec48127_9062_1_180 B (ec48127_9062_1_343 K)

omit g in
@[reducible] noncomputable def ec48127_9062_1_432 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7891867750444299252918091980800) ec48127_9062_1_404

omit g in
@[reducible] noncomputable def ec48127_9062_1_445 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_9062_1_432

omit g in
@[reducible] noncomputable def ec48127_9062_1_446 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_9062_1_432

omit g in
@[reducible] noncomputable def ec48127_9062_1_450 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) ec48127_9062_1_57) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) ec48127_9062_1_57 ec48127_9062_1_42 ec48127_9062_1_352

omit g in
@[reducible] noncomputable def ec48127_9062_1_454 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) ec48127_9062_1_58) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) ec48127_9062_1_58 ec48127_9062_1_41 ec48127_9062_1_355

omit g in
@[reducible] noncomputable def ec48127_9062_1_457 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 30948028745486219909726182400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 30948028745486219909726182400) ec48127_9062_1_47) :=
  fun (K J : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 30948028745486219909726182400) ec48127_9062_1_47 (ec48127_9062_1_34 J) (ec48127_9062_1_358 K)

omit g in
@[reducible] noncomputable def ec48127_9062_1_458 :
    Nat :=
  ec48127_9062_1_445 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_9062_1_459 :
    Nat :=
  ec48127_9062_1_446 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_9062_1_467 :
    Nat :=
  Nat.mul (nat_lit 70) ec48127_9062_1_458

omit g in
@[reducible] noncomputable def ec48127_9062_1_468 :
    Nat :=
  ec48127_9062_1_446 ec48127_9062_1_21

omit g in
@[reducible] noncomputable def ec48127_9062_1_469 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec48127_9062_1_458

omit g in
@[reducible] noncomputable def ec48127_9062_1_471 :
    Nat :=
  ec48127_9062_1_445 ec48127_9062_1_21

omit g in
@[reducible] noncomputable def ec48127_9062_1_475 :
    Nat :=
  Nat.add ec48127_9062_1_304 ec48127_9062_1_321

omit g in
@[reducible] noncomputable def ec48127_9062_1_477 :
    Nat :=
  Nat.add (nat_lit 0) ec48127_9062_1_458

omit g in
@[reducible] noncomputable def ec48127_9062_1_478 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec48127_9062_1_459

omit g in
@[reducible] noncomputable def ec48127_9062_1_482 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1036) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1036) (nat_lit 1)) :=
  fun (K J : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1036) (nat_lit 1) (ec48127_9062_1_434 K J) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1036))

omit g in
@[reducible] noncomputable def ec48127_9062_1_492 :
    Nat :=
  ec48127_9062_1_445 ec48127_9062_1_72

omit g in
@[reducible] noncomputable def ec48127_9062_1_494 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1972966937611074813113794551039)) ec48127_9062_1_477

omit g in
@[reducible] noncomputable def ec48127_9062_1_495 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 49992) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49992) ec48127_9062_1_3) :=
  fun (K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 49992) ec48127_9062_1_3 (ec48127_9062_1_354 K) ec48127_9062_1_214

omit g in
@[reducible] noncomputable def ec48127_9062_1_501 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec48127_9062_1_29) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) ec48127_9062_1_29 ec48127_9062_1_359 ec48127_9062_1_186

omit g in
@[reducible] noncomputable def ec48127_9062_1_502 :
    Nat :=
  ec48127_9062_1_446 ec48127_9062_1_105

omit g in
@[reducible] noncomputable def ec48127_9062_1_503 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec48127_9062_1_7) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) ec48127_9062_1_7 ec48127_9062_1_359 ec48127_9062_1_205

omit g in
@[reducible] noncomputable def ec48127_9062_1_504 :
    Nat :=
  ec48127_9062_1_445 ec48127_9062_1_105

omit g in
@[reducible] noncomputable def ec48127_9062_1_510 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (B K : Real) ↦ ec48127_9062_1_141 (ec48127_9062_1_430 B K)

omit g in
@[reducible] noncomputable def ec48127_9062_1_517 :
    Nat :=
  ec48127_9062_1_446 ec48127_9062_1_168

omit g in
@[reducible] noncomputable def ec48127_9062_1_520 :
    Nat :=
  ec48127_9062_1_445 ec48127_9062_1_168

omit g in
@[reducible] noncomputable def ec48127_9062_1_522 :
    Nat :=
  Nat.add (nat_lit 0) ec48127_9062_1_504

omit g in
@[reducible] noncomputable def ec48127_9062_1_528 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1382920) ec48127_9062_1_91 ec48127_9062_1_454

omit g in
@[reducible] noncomputable def ec48127_9062_1_530 :
    Nat :=
  ec48127_9062_1_445 ec48127_9062_1_216

omit g in
@[reducible] noncomputable def ec48127_9062_1_531 :
    Nat :=
  Nat.mul (nat_lit 100) ec48127_9062_1_517

omit g in
@[reducible] noncomputable def ec48127_9062_1_534 :
    Nat :=
  ec48127_9062_1_446 ec48127_9062_1_216

omit g in
@[reducible] noncomputable def ec48127_9062_1_537 :
    Nat :=
  Nat.mul (nat_lit 1) ec48127_9062_1_520

omit g in
@[reducible] noncomputable def ec48127_9062_1_538 :
    Nat :=
  ec48127_9062_1_17 ec48127_9062_1_522

omit g in
@[reducible] noncomputable def ec48127_9062_1_539 :
    Nat :=
  ec48127_9062_1_445 ec48127_9062_1_255

omit g in
@[reducible] noncomputable def ec48127_9062_1_540 :
    Nat :=
  ec48127_9062_1_446 ec48127_9062_1_255

omit g in
@[reducible] noncomputable def ec48127_9062_1_543 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) ec48127_9062_1_100) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) ec48127_9062_1_100 ec48127_9062_1_37 ec48127_9062_1_450

omit g in
@[reducible] noncomputable def ec48127_9062_1_544 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec48127_9062_1_61 ec48127_9062_1_501

omit g in
@[reducible] noncomputable def ec48127_9062_1_551 :
    Nat :=
  ec48127_9062_1_446 ec48127_9062_1_301

omit g in
@[reducible] noncomputable def ec48127_9062_1_555 :
    Nat :=
  ec48127_9062_1_445 ec48127_9062_1_301

omit g in
@[reducible] noncomputable def ec48127_9062_1_557 :
    Nat :=
  Nat.add ec48127_9062_1_415 ec48127_9062_1_321

omit g in
@[reducible] noncomputable def ec48127_9062_1_558 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 49992) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49992) ec48127_9062_1_44) :=
  fun (K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 49992) ec48127_9062_1_44 (ec48127_9062_1_0 K) (ec48127_9062_1_495 K)

omit g in
@[reducible] noncomputable def ec48127_9062_1_559 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32767000058982200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32767000058982200) ec48127_9062_1_48) :=
  fun (J : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32767000058982200) ec48127_9062_1_48 ec48127_9062_1_359 (ec48127_9062_1_345 J)

omit g in
@[reducible] noncomputable def ec48127_9062_1_560 :
    Nat :=
  ec48127_9062_1_446 ec48127_9062_1_315

omit g in
@[reducible] noncomputable def ec48127_9062_1_561 :
    Nat :=
  Nat.mul (nat_lit 65536) ec48127_9062_1_551

omit g in
@[reducible] noncomputable def ec48127_9062_1_562 :
    Nat :=
  Nat.add ec48127_9062_1_273 ec48127_9062_1_475

omit g in
@[reducible] noncomputable def ec48127_9062_1_563 :
    Nat :=
  ec48127_9062_1_445 ec48127_9062_1_315

omit g in
@[reducible] noncomputable def ec48127_9062_1_567 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec48127_9062_1_11) :=
  fun (K J : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) ec48127_9062_1_11 (ec48127_9062_1_413 K J) (ec48127_9062_1_311 K J)

omit g in
@[reducible] noncomputable def ec48127_9062_1_568 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec48127_9062_1_70) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) ec48127_9062_1_70 ec48127_9062_1_41 ec48127_9062_1_503

omit g in
@[reducible] noncomputable def ec48127_9062_1_569 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec48127_9062_1_26) :=
  fun (K J : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec48127_9062_1_26 (ec48127_9062_1_413 K J) (ec48127_9062_1_309 K J)

omit g in
@[reducible] noncomputable def ec48127_9062_1_570 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec48127_9062_1_60) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) ec48127_9062_1_60 ec48127_9062_1_359 ec48127_9062_1_356

omit g in
@[reducible] noncomputable def ec48127_9062_1_571 :
    Nat :=
  ec48127_9062_1_446 ec48127_9062_1_341

omit g in
@[reducible] noncomputable def ec48127_9062_1_573 :
    Nat :=
  ec48127_9062_1_445 ec48127_9062_1_341

omit g in
@[reducible] noncomputable def ec48127_9062_1_575 :
    Nat :=
  ec48127_9062_1_446 ec48127_9062_1_366

omit g in
@[reducible] noncomputable def ec48127_9062_1_576 :
    Nat :=
  ec48127_9062_1_445 ec48127_9062_1_366

omit g in
@[reducible] noncomputable def ec48127_9062_1_577 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec48127_9062_1_6) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) ec48127_9062_1_6 ec48127_9062_1_493 ec48127_9062_1_213

omit g in
@[reducible] noncomputable def ec48127_9062_1_578 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 572520) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 572520) ec48127_9062_1_56) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 572520) ec48127_9062_1_56 ec48127_9062_1_359 ec48127_9062_1_381

omit g in
@[reducible] noncomputable def ec48127_9062_1_582 :
    Nat :=
  ec48127_9062_1_446 ec48127_9062_1_374

omit g in
@[reducible] noncomputable def ec48127_9062_1_584 :
    Nat :=
  ec48127_9062_1_445 ec48127_9062_1_374

omit g in
@[reducible] noncomputable def ec48127_9062_1_586 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec48127_9062_1_15) :=
  ec48127_9062_1_69 ec48127_9062_1_511 ec48127_9062_1_194

omit g in
@[reducible] noncomputable def ec48127_9062_1_589 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec48127_9062_1_147 ec48127_9062_1_543

omit g in
@[reducible] noncomputable def ec48127_9062_1_591 :
    Nat :=
  Nat.mul (nat_lit 256) ec48127_9062_1_582

omit g in
@[reducible] noncomputable def ec48127_9062_1_597 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 49992) ec48127_9062_1_99 (ec48127_9062_1_558 K)

omit g in
@[reducible] noncomputable def ec48127_9062_1_600 :
    Nat :=
  ec48127_9062_1_445 ec48127_9062_1_397

omit g in
@[reducible] noncomputable def ec48127_9062_1_601 :
    Nat :=
  ec48127_9062_1_446 ec48127_9062_1_397

omit g in
@[reducible] noncomputable def ec48127_9062_1_611 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec48127_9062_1_110 ec48127_9062_1_570

omit g in
@[reducible] noncomputable def ec48127_9062_1_613 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec48127_9062_1_109 ec48127_9062_1_568

omit g in
@[reducible] noncomputable def ec48127_9062_1_614 :
    Nat :=
  ec48127_9062_1_446 ec48127_9062_1_404

omit g in
@[reducible] noncomputable def ec48127_9062_1_621 :
    Nat :=
  ec48127_9062_1_445 ec48127_9062_1_404

omit g in
@[reducible] noncomputable def ec48127_9062_1_632 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec48127_9062_1_71 ec48127_9062_1_577

omit g in
@[reducible] noncomputable def ec48127_9062_1_635 :
    Nat :=
  Nat.mul (nat_lit 256) ec48127_9062_1_614

omit g in
@[reducible] noncomputable def ec48127_9062_1_639 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 30948028745486219909726182400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 30948028745486219909726182400) ec48127_9062_1_104) :=
  fun (K J : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 30948028745486219909726182400) ec48127_9062_1_104 ec48127_9062_1_359 (ec48127_9062_1_457 K J)

omit g in
@[reducible] noncomputable def ec48127_9062_1_644 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec48127_9062_1_73) :=
  fun (B : Real) ↦ ec48127_9062_1_180 B ec48127_9062_1_586

omit g in
@[reducible] noncomputable def ec48127_9062_1_646 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1036) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1036) ec48127_9062_1_32) :=
  fun (K J : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1036) ec48127_9062_1_32 (ec48127_9062_1_399 K J) (ec48127_9062_1_482 K J)

omit g in
@[reducible] noncomputable def ec48127_9062_1_648 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec48127_9062_1_73) :=
  ec48127_9062_1_92 ec48127_9062_1_511 ec48127_9062_1_353

omit g in
@[reducible] noncomputable def ec48127_9062_1_658 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (B : Real) ↦ ec48127_9062_1_141 (ec48127_9062_1_644 B)

omit g in
@[reducible] noncomputable def ec48127_9062_1_663 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec48127_9062_1_141 ec48127_9062_1_648

omit g in
@[reducible] noncomputable def ec48127_9062_1_665 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 30948028745486219909726182400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 30948028745486219909726182400) ec48127_9062_1_151) :=
  fun (K J : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 30948028745486219909726182400) ec48127_9062_1_151 (Real.exp K) (ec48127_9062_1_639 K J)

omit g in
@[reducible] noncomputable def ec48127_9062_1_671 :
    Nat :=
  Nat.add ec48127_9062_1_534 ec48127_9062_1_471

omit g in
@[reducible] noncomputable def ec48127_9062_1_673 :
    Nat :=
  Nat.add ec48127_9062_1_531 ec48127_9062_1_467

omit g in
@[reducible] noncomputable def ec48127_9062_1_674 :
    Nat :=
  Nat.add ec48127_9062_1_492 ec48127_9062_1_537

omit g in
@[reducible] noncomputable def ec48127_9062_1_675 :
    Nat :=
  Nat.add ec48127_9062_1_539 ec48127_9062_1_469

omit g in
@[reducible] noncomputable def ec48127_9062_1_676 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 127)) ec48127_9062_1_673

omit g in
@[reducible] noncomputable def ec48127_9062_1_677 :
    Nat :=
  ec48127_9062_1_30 ec48127_9062_1_671

omit g in
@[reducible] noncomputable def ec48127_9062_1_681 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 572520) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 572520) ec48127_9062_1_103) :=
  fun (K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 572520) ec48127_9062_1_103 (ec48127_9062_1_354 K) ec48127_9062_1_578

omit g in
@[reducible] noncomputable def ec48127_9062_1_684 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1036) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1036) ec48127_9062_1_43) :=
  fun (K J : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1036) ec48127_9062_1_43 (ec48127_9062_1_269 K J) (ec48127_9062_1_646 K J)

omit g in
@[reducible] noncomputable def ec48127_9062_1_685 :
    Nat :=
  Nat.add ec48127_9062_1_540 ec48127_9062_1_530

omit g in
@[reducible] noncomputable def ec48127_9062_1_688 :
    Nat :=
  Nat.add ec48127_9062_1_502 ec48127_9062_1_573

omit g in
@[reducible] noncomputable def ec48127_9062_1_689 :
    Nat :=
  Nat.add ec48127_9062_1_478 ec48127_9062_1_584

omit g in
@[reducible] noncomputable def ec48127_9062_1_691 :
    Nat :=
  ec48127_9062_1_30 ec48127_9062_1_685

omit g in
@[reducible] noncomputable def ec48127_9062_1_694 :
    Nat :=
  ec48127_9062_1_17 ec48127_9062_1_688

omit g in
@[reducible] noncomputable def ec48127_9062_1_695 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 106954751999)) ec48127_9062_1_689

omit g in
@[reducible] noncomputable def ec48127_9062_1_700 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 572520) ec48127_9062_1_169 (ec48127_9062_1_681 K)

omit g in
@[reducible] noncomputable def ec48127_9062_1_701 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32767000058982200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32767000058982200) ec48127_9062_1_90) :=
  fun (J : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32767000058982200) ec48127_9062_1_90 ec48127_9062_1_493 (ec48127_9062_1_559 J)

omit g in
@[reducible] noncomputable def ec48127_9062_1_708 :
    Nat :=
  Nat.add ec48127_9062_1_562 ec48127_9062_1_557

omit g in
@[reducible] noncomputable def ec48127_9062_1_712 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7891867750444299252918091980800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7891867750444299252918091980800) ec48127_9062_1_21) :=
  fun (K J : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7891867750444299252918091980800) ec48127_9062_1_21 (ec48127_9062_1_680 K J) ec48127_9062_1_187

omit g in
@[reducible] noncomputable def ec48127_9062_1_713 :
    Nat :=
  Nat.add ec48127_9062_1_560 ec48127_9062_1_571

omit g in
@[reducible] noncomputable def ec48127_9062_1_716 :
    Nat :=
  Nat.add ec48127_9062_1_575 ec48127_9062_1_563

omit g in
@[reducible] noncomputable def ec48127_9062_1_717 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec48127_9062_1_64) :=
  fun (K J : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec48127_9062_1_64 (ec48127_9062_1_556 K J) (ec48127_9062_1_569 K J)

omit g in
@[reducible] noncomputable def ec48127_9062_1_718 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec48127_9062_1_22) :=
  fun (K J : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) ec48127_9062_1_22 (ec48127_9062_1_679 K J) (ec48127_9062_1_310 K J)

omit g in
@[reducible] noncomputable def ec48127_9062_1_719 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec48127_9062_1_63) :=
  fun (K J : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) ec48127_9062_1_63 (ec48127_9062_1_556 K J) (ec48127_9062_1_567 K J)

omit g in
@[reducible] noncomputable def ec48127_9062_1_720 :
    Nat :=
  ec48127_9062_1_17 ec48127_9062_1_716

omit g in
@[reducible] noncomputable def ec48127_9062_1_721 :
    Nat :=
  Nat.add ec48127_9062_1_635 ec48127_9062_1_539

omit g in
@[reducible] noncomputable def ec48127_9062_1_724 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1036) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1036) ec48127_9062_1_101) :=
  fun (K J : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1036) ec48127_9062_1_101 (ec48127_9062_1_177 K J) (ec48127_9062_1_684 K J)

omit g in
@[reducible] noncomputable def ec48127_9062_1_725 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32767000058982200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32767000058982200) ec48127_9062_1_157) :=
  fun (B J : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32767000058982200) ec48127_9062_1_157 B (ec48127_9062_1_701 J)

omit g in
@[reducible] noncomputable def ec48127_9062_1_726 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 30948028745486219909726182400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 30948028745486219909726182400) ec48127_9062_1_188) :=
  fun (K J : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 30948028745486219909726182400) ec48127_9062_1_188 (ec48127_9062_1_328 K) (ec48127_9062_1_665 K J)

omit g in
@[reducible] noncomputable def ec48127_9062_1_728 :
    Nat :=
  ec48127_9062_1_24 ec48127_9062_1_721

omit g in
@[reducible] noncomputable def ec48127_9062_1_729 :
    Nat :=
  Nat.add ec48127_9062_1_591 ec48127_9062_1_576

omit g in
@[reducible] noncomputable def ec48127_9062_1_734 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec48127_9062_1_102 (ec48127_9062_1_717 K J)

omit g in
@[reducible] noncomputable def ec48127_9062_1_740 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec48127_9062_1_106 (ec48127_9062_1_719 K J)

omit g in
@[reducible] noncomputable def ec48127_9062_1_743 :
    Nat :=
  ec48127_9062_1_17 ec48127_9062_1_729

omit g in
@[reducible] noncomputable def ec48127_9062_1_744 :
    Nat :=
  Nat.add ec48127_9062_1_468 ec48127_9062_1_674

omit g in
@[reducible] noncomputable def ec48127_9062_1_746 :
    Nat :=
  Nat.add ec48127_9062_1_601 ec48127_9062_1_621

omit g in
@[reducible] noncomputable def ec48127_9062_1_748 :
    Nat :=
  ec48127_9062_1_30 ec48127_9062_1_744

omit g in
@[reducible] noncomputable def ec48127_9062_1_749 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1036) ec48127_9062_1_144 (ec48127_9062_1_724 K J)

omit g in
@[reducible] noncomputable def ec48127_9062_1_756 :
    Nat :=
  ec48127_9062_1_30 ec48127_9062_1_746

omit g in
@[reducible] noncomputable def ec48127_9062_1_759 :
    Nat :=
  Nat.add ec48127_9062_1_538 ec48127_9062_1_676

omit g in
@[reducible] noncomputable def ec48127_9062_1_761 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 30948028745486219909726182400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 30948028745486219909726182400) ec48127_9062_1_274) :=
  fun (K J : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 30948028745486219909726182400) ec48127_9062_1_274 (ec48127_9062_1_39 K) (ec48127_9062_1_726 K J)

omit g in
@[reducible] noncomputable def ec48127_9062_1_762 :
    Nat :=
  Nat.add ec48127_9062_1_561 ec48127_9062_1_675

omit g in
@[reducible] noncomputable def ec48127_9062_1_764 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 6374)) ec48127_9062_1_762

omit g in
@[reducible] noncomputable def ec48127_9062_1_765 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec48127_9062_1_50) :=
  fun (K J : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) ec48127_9062_1_50 (ec48127_9062_1_413 K J) (ec48127_9062_1_718 K J)

omit g in
@[reducible] noncomputable def ec48127_9062_1_767 :
    Nat :=
  Nat.add ec48127_9062_1_713 ec48127_9062_1_555

omit g in
@[reducible] noncomputable def ec48127_9062_1_768 :
    Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32767000058982200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32767000058982200) ec48127_9062_1_207) :=
  fun (B K J : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32767000058982200) ec48127_9062_1_207 (ec48127_9062_1_425 K J) (ec48127_9062_1_725 B J)

omit g in
@[reducible] noncomputable def ec48127_9062_1_769 :
    Nat :=
  ec48127_9062_1_17 ec48127_9062_1_767

omit g in
@[reducible] noncomputable def ec48127_9062_1_771 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7891867750444299252918091980800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7891867750444299252918091980800) ec48127_9062_1_72) :=
  fun (K J : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7891867750444299252918091980800) ec48127_9062_1_72 (ec48127_9062_1_564 K J) (ec48127_9062_1_712 K J)

omit g in
@[reducible] noncomputable def ec48127_9062_1_773 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 30948028745486219909726182400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 30948028745486219909726182400) ec48127_9062_1_297) :=
  fun (K J : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 30948028745486219909726182400) ec48127_9062_1_297 (ec48127_9062_1_238 K J) (ec48127_9062_1_761 K J)

omit g in
@[reducible] noncomputable def ec48127_9062_1_775 :
    Nat :=
  Nat.add ec48127_9062_1_494 ec48127_9062_1_759

omit g in
@[reducible] noncomputable def ec48127_9062_1_779 :
    Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32767000058982200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32767000058982200) ec48127_9062_1_248) :=
  fun (B K J : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32767000058982200) ec48127_9062_1_248 K (ec48127_9062_1_768 B K J)

omit g in
@[reducible] noncomputable def ec48127_9062_1_782 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7891867750444299252918091980800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7891867750444299252918091980800) ec48127_9062_1_105) :=
  fun (K J : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7891867750444299252918091980800) ec48127_9062_1_105 ec48127_9062_1_131 (ec48127_9062_1_771 K J)

omit g in
@[reducible] noncomputable def ec48127_9062_1_784 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 30948028745486219909726182400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 30948028745486219909726182400) ec48127_9062_1_325) :=
  fun (K J : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 30948028745486219909726182400) ec48127_9062_1_325 (ec48127_9062_1_264 K J) (ec48127_9062_1_773 K J)

omit g in
@[reducible] noncomputable def ec48127_9062_1_786 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec48127_9062_1_96) :=
  fun (K J : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) ec48127_9062_1_96 (ec48127_9062_1_556 K J) (ec48127_9062_1_765 K J)

omit g in
@[reducible] noncomputable def ec48127_9062_1_788 :
    Nat :=
  Nat.add ec48127_9062_1_691 ec48127_9062_1_720

omit g in
@[reducible] noncomputable def ec48127_9062_1_789 :
    Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32767000058982200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32767000058982200) ec48127_9062_1_298) :=
  fun (B K J : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32767000058982200) ec48127_9062_1_298 (ec48127_9062_1_354 K) (ec48127_9062_1_779 B K J)

omit g in
theorem ec48127_9062_1_790 :
    ∀ (K J : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec48127_9062_1_139 (ec48127_9062_1_786 K J) ec48127_9062_1_139 (ec48127_9062_1_786 K J) :=
  fun (K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 20) ec48127_9062_1_139 (ec48127_9062_1_786 K J)

omit g in
theorem ec48127_9062_1_791 :
    ∀ (K J : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec48127_9062_1_139 (ec48127_9062_1_786 K J) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec48127_9062_1_139 (ec48127_9062_1_786 K J) d t :=
  fun (K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 20) ec48127_9062_1_139 (ec48127_9062_1_786 K J)

omit g in
theorem ec48127_9062_1_792 :
    ∀ (K J : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec48127_9062_1_139 (ec48127_9062_1_786 K J) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec48127_9062_1_139 (ec48127_9062_1_786 K J)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_9062_1_139 d) :=
  fun (K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 20) ec48127_9062_1_139 (ec48127_9062_1_786 K J)

omit g in
@[reducible] noncomputable def ec48127_9062_1_793 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec48127_9062_1_139 (ec48127_9062_1_786 K J)

omit g in
theorem ec48127_9062_1_794 :
    ∀ (K J : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec48127_9062_1_139 (ec48127_9062_1_786 K J) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec48127_9062_1_139 (ec48127_9062_1_786 K J)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_9062_1_139 d) :=
  fun (K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 20) ec48127_9062_1_139 (ec48127_9062_1_786 K J)

omit g in
@[reducible] noncomputable def ec48127_9062_1_795 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7891867750444299252918091980800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7891867750444299252918091980800) ec48127_9062_1_168) :=
  fun (K J : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7891867750444299252918091980800) ec48127_9062_1_168 ec48127_9062_1_359 (ec48127_9062_1_782 K J)

omit g in
theorem ec48127_9062_1_797 :
    ∀ (K J : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_793 K J) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_793 K J) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_793 K J) (Nat.add k l) (Bool.or s t) :=
  fun (K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec48127_9062_1_793 K J)

omit g in
@[reducible] noncomputable def ec48127_9062_1_798 :
    Nat :=
  Nat.add ec48127_9062_1_695 ec48127_9062_1_748

omit g in
@[reducible] noncomputable def ec48127_9062_1_803 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 30948028745486219909726182400) ec48127_9062_1_338 (ec48127_9062_1_784 K J)

omit g in
@[reducible] noncomputable def ec48127_9062_1_809 :
    Nat :=
  Nat.add ec48127_9062_1_756 ec48127_9062_1_694

omit g in
@[reducible] noncomputable def ec48127_9062_1_815 :
    Nat :=
  Nat.add ec48127_9062_1_743 ec48127_9062_1_728

omit g in
@[reducible] noncomputable def ec48127_9062_1_816 :
    Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32767000058982200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32767000058982200) ec48127_9062_1_319) :=
  fun (B K J : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32767000058982200) ec48127_9062_1_319 (ec48127_9062_1_39 K) (ec48127_9062_1_789 B K J)

omit g in
@[reducible] noncomputable def ec48127_9062_1_818 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7891867750444299252918091980800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7891867750444299252918091980800) ec48127_9062_1_216) :=
  fun (K J : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7891867750444299252918091980800) ec48127_9062_1_216 (ec48127_9062_1_283 K J) (ec48127_9062_1_795 K J)

omit g in
@[reducible] noncomputable def ec48127_9062_1_826 :
    Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32767000058982200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32767000058982200) ec48127_9062_1_346) :=
  fun (B K J : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32767000058982200) ec48127_9062_1_346 (ec48127_9062_1_0 K) (ec48127_9062_1_816 B K J)

omit g in
@[reducible] noncomputable def ec48127_9062_1_828 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7891867750444299252918091980800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7891867750444299252918091980800) ec48127_9062_1_255) :=
  fun (K J : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7891867750444299252918091980800) ec48127_9062_1_255 (ec48127_9062_1_189 K J) (ec48127_9062_1_818 K J)

omit g in
@[reducible] noncomputable def ec48127_9062_1_831 :
    Nat :=
  Nat.add ec48127_9062_1_769 ec48127_9062_1_764

omit g in
@[reducible] noncomputable def ec48127_9062_1_832 :
    Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32767000058982200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32767000058982200) ec48127_9062_1_360) :=
  fun (B K J : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32767000058982200) ec48127_9062_1_360 (ec48127_9062_1_238 K J) (ec48127_9062_1_826 B K J)

omit g in
@[reducible] noncomputable def ec48127_9062_1_833 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7891867750444299252918091980800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7891867750444299252918091980800) ec48127_9062_1_301) :=
  fun (K J : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7891867750444299252918091980800) ec48127_9062_1_301 (ec48127_9062_1_264 K J) (ec48127_9062_1_828 K J)

omit g in
@[reducible] noncomputable def ec48127_9062_1_840 :
    Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (B K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32767000058982200) ec48127_9062_1_369 (ec48127_9062_1_832 B K J)

omit g in
@[reducible] noncomputable def ec48127_9062_1_850 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7891867750444299252918091980800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7891867750444299252918091980800) ec48127_9062_1_315) :=
  fun (K J : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7891867750444299252918091980800) ec48127_9062_1_315 (ec48127_9062_1_53 K) (ec48127_9062_1_833 K J)

omit g in
@[reducible] noncomputable def ec48127_9062_1_855 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7891867750444299252918091980800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7891867750444299252918091980800) ec48127_9062_1_341) :=
  fun (K J : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7891867750444299252918091980800) ec48127_9062_1_341 (ec48127_9062_1_34 J) (ec48127_9062_1_850 K J)

omit g in
@[reducible] noncomputable def ec48127_9062_1_860 :
    Nat :=
  Nat.add ec48127_9062_1_677 ec48127_9062_1_831

omit g in
@[reducible] noncomputable def ec48127_9062_1_861 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7891867750444299252918091980800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7891867750444299252918091980800) ec48127_9062_1_366) :=
  fun (K J : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7891867750444299252918091980800) ec48127_9062_1_366 (Real.exp K) (ec48127_9062_1_855 K J)

omit g in
@[reducible] noncomputable def ec48127_9062_1_863 :
    Nat :=
  Nat.add ec48127_9062_1_788 ec48127_9062_1_809

omit g in
@[reducible] noncomputable def ec48127_9062_1_864 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7891867750444299252918091980800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7891867750444299252918091980800) ec48127_9062_1_374) :=
  fun (K J : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7891867750444299252918091980800) ec48127_9062_1_374 (ec48127_9062_1_328 K) (ec48127_9062_1_861 K J)

omit g in
@[reducible] noncomputable def ec48127_9062_1_866 :
    Nat :=
  Nat.add ec48127_9062_1_798 ec48127_9062_1_815

omit g in
@[reducible] noncomputable def ec48127_9062_1_867 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7891867750444299252918091980800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7891867750444299252918091980800) ec48127_9062_1_397) :=
  fun (K J : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7891867750444299252918091980800) ec48127_9062_1_397 (ec48127_9062_1_269 K J) (ec48127_9062_1_864 K J)

omit g in
@[reducible] noncomputable def ec48127_9062_1_870 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7891867750444299252918091980800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7891867750444299252918091980800) ec48127_9062_1_404) :=
  fun (K J : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7891867750444299252918091980800) ec48127_9062_1_404 (ec48127_9062_1_177 K J) (ec48127_9062_1_867 K J)

omit g in
theorem ec48127_9062_1_871 :
    ∀ (K J : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7891867750444299252918091980800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7891867750444299252918091980800) ec48127_9062_1_432 (ec48127_9062_1_870 K J) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7891867750444299252918091980800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7891867750444299252918091980800) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7891867750444299252918091980800) ec48127_9062_1_432 (ec48127_9062_1_870 K J)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_9062_1_432 d) :=
  fun (K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 7891867750444299252918091980800) ec48127_9062_1_432 (ec48127_9062_1_870 K J)

omit g in
theorem ec48127_9062_1_872 :
    ∀ (K J : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7891867750444299252918091980800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7891867750444299252918091980800) ec48127_9062_1_432 (ec48127_9062_1_870 K J) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7891867750444299252918091980800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7891867750444299252918091980800) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7891867750444299252918091980800) ec48127_9062_1_432 (ec48127_9062_1_870 K J) d t :=
  fun (K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 7891867750444299252918091980800) ec48127_9062_1_432 (ec48127_9062_1_870 K J)

omit g in
theorem ec48127_9062_1_873 :
    ∀ (K J : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7891867750444299252918091980800) ec48127_9062_1_432 (ec48127_9062_1_870 K J) ec48127_9062_1_432 (ec48127_9062_1_870 K J) :=
  fun (K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 7891867750444299252918091980800) ec48127_9062_1_432 (ec48127_9062_1_870 K J)

omit g in
@[reducible] noncomputable def ec48127_9062_1_874 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7891867750444299252918091980800) ec48127_9062_1_432 (ec48127_9062_1_870 K J)

omit g in
theorem ec48127_9062_1_875 :
    ∀ (K J : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7891867750444299252918091980800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7891867750444299252918091980800) ec48127_9062_1_432 (ec48127_9062_1_870 K J) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7891867750444299252918091980800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7891867750444299252918091980800) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7891867750444299252918091980800) ec48127_9062_1_432 (ec48127_9062_1_870 K J)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_9062_1_432 d) :=
  fun (K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 7891867750444299252918091980800) ec48127_9062_1_432 (ec48127_9062_1_870 K J)

omit g in
theorem ec48127_9062_1_876 :
    ∀ (K J x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_9062_1_874 K J) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_9062_1_874 K J) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_9062_1_874 K J) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec48127_9062_1_874 K J)

omit g in
theorem ec48127_9062_1_877 :
    ∀ (K J x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_9062_1_874 K J) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_9062_1_874 K J) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_874 K J) (Nat.add k l) Bool.false :=
  fun (K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec48127_9062_1_874 K J)

omit g in
theorem ec48127_9062_1_878 :
    ∀ (K J : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_874 K J) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_874 K J) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_874 K J) (Nat.add k l) (Bool.or s t) :=
  fun (K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec48127_9062_1_874 K J)

omit g in
theorem ec48127_9062_1_879 :
    ∀ (K J x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_9062_1_874 K J) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_9062_1_874 K J) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_874 K J) (Nat.add k l) Bool.true :=
  fun (K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec48127_9062_1_874 K J)

omit g in
theorem ec48127_9062_1_881 :
    ∀ (K J x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_9062_1_874 K J) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_9062_1_874 K J) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec48127_9062_1_874 K J)

omit g in
theorem ec48127_9062_1_883 :
    ∀ (K J : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_874 K J) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_874 K J) (Nat.mul (Nat.succ n) k) s :=
  fun (K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec48127_9062_1_874 K J)

omit g in
theorem ec48127_9062_1_888 :
    ∀ (K J : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_9062_1_874 K J) ec48127_9062_1_78 ec48127_9062_1_458 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_9062_1_874 K J) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec48127_9062_1_78) (Nat.mul n ec48127_9062_1_458) :=
  fun (K J : Real) ↦ ec48127_9062_1_881 K J ec48127_9062_1_78 ec48127_9062_1_458

omit g in
@[reducible] noncomputable def ec48127_9062_1_889 :
    Nat :=
  Nat.add ec48127_9062_1_775 ec48127_9062_1_863

omit g in
theorem ec48127_9062_1_890 :
    ∀ (K J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec48127_9062_1_139 (ec48127_9062_1_786 K J)) (ec48127_9062_1_556 K J) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_9062_1_139 ec48127_9062_1_96) :=
  fun (K J : Real) ↦ ec48127_9062_1_792 K J ec48127_9062_1_96 (ec48127_9062_1_556 K J) (ec48127_9062_1_765 K J) (ec48127_9062_1_790 K J)

omit g in
theorem ec48127_9062_1_891 :
    ∀ (K J : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec48127_9062_1_139 (ec48127_9062_1_786 K J) ec48127_9062_1_96 (ec48127_9062_1_765 K J) :=
  fun (K J : Real) ↦ ec48127_9062_1_791 K J ec48127_9062_1_96 (ec48127_9062_1_556 K J) (ec48127_9062_1_765 K J) (ec48127_9062_1_790 K J)

omit g in
@[reducible] noncomputable def ec48127_9062_1_897 :
    Nat :=
  Nat.add ec48127_9062_1_860 ec48127_9062_1_866

omit g in
theorem ec48127_9062_1_899 :
    ∀ (K J : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec48127_9062_1_139 (ec48127_9062_1_786 K J) ec48127_9062_1_50 (ec48127_9062_1_718 K J) :=
  fun (K J : Real) ↦ ec48127_9062_1_791 K J ec48127_9062_1_50 (ec48127_9062_1_413 K J) (ec48127_9062_1_718 K J) (ec48127_9062_1_891 K J)

omit g in
theorem ec48127_9062_1_901 :
    ∀ (K J : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec48127_9062_1_139 (ec48127_9062_1_786 K J) ec48127_9062_1_22 (ec48127_9062_1_310 K J) :=
  fun (K J : Real) ↦ ec48127_9062_1_791 K J ec48127_9062_1_22 (ec48127_9062_1_679 K J) (ec48127_9062_1_310 K J) (ec48127_9062_1_899 K J)

omit g in
theorem ec48127_9062_1_904 :
    ∀ (K J : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7891867750444299252918091980800) ec48127_9062_1_432 (ec48127_9062_1_870 K J) ec48127_9062_1_404 (ec48127_9062_1_867 K J) :=
  fun (K J : Real) ↦ ec48127_9062_1_872 K J ec48127_9062_1_404 (ec48127_9062_1_177 K J) (ec48127_9062_1_867 K J) (ec48127_9062_1_873 K J)

omit g in
theorem ec48127_9062_1_915 :
    ∀ (K J : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7891867750444299252918091980800) ec48127_9062_1_432 (ec48127_9062_1_870 K J) ec48127_9062_1_397 (ec48127_9062_1_864 K J) :=
  fun (K J : Real) ↦ ec48127_9062_1_872 K J ec48127_9062_1_397 (ec48127_9062_1_269 K J) (ec48127_9062_1_864 K J) (ec48127_9062_1_904 K J)

omit g in
theorem ec48127_9062_1_921 :
    ∀ (K J : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7891867750444299252918091980800) ec48127_9062_1_432 (ec48127_9062_1_870 K J) ec48127_9062_1_374 (ec48127_9062_1_861 K J) :=
  fun (K J : Real) ↦ ec48127_9062_1_872 K J ec48127_9062_1_374 (ec48127_9062_1_328 K) (ec48127_9062_1_861 K J) (ec48127_9062_1_915 K J)

omit g in
theorem ec48127_9062_1_925 :
    ∀ (K J : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7891867750444299252918091980800) ec48127_9062_1_432 (ec48127_9062_1_870 K J) ec48127_9062_1_366 (ec48127_9062_1_855 K J) :=
  fun (K J : Real) ↦ ec48127_9062_1_872 K J ec48127_9062_1_366 (Real.exp K) (ec48127_9062_1_855 K J) (ec48127_9062_1_921 K J)

omit g in
theorem ec48127_9062_1_928 :
    ∀ (K J : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7891867750444299252918091980800) ec48127_9062_1_432 (ec48127_9062_1_870 K J) ec48127_9062_1_341 (ec48127_9062_1_850 K J) :=
  fun (K J : Real) ↦ ec48127_9062_1_872 K J ec48127_9062_1_341 (ec48127_9062_1_34 J) (ec48127_9062_1_850 K J) (ec48127_9062_1_925 K J)

omit g in
theorem ec48127_9062_1_930 :
    ∀ (K J : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7891867750444299252918091980800) ec48127_9062_1_432 (ec48127_9062_1_870 K J) ec48127_9062_1_315 (ec48127_9062_1_833 K J) :=
  fun (K J : Real) ↦ ec48127_9062_1_872 K J ec48127_9062_1_315 (ec48127_9062_1_53 K) (ec48127_9062_1_833 K J) (ec48127_9062_1_928 K J)

omit g in
theorem ec48127_9062_1_931 :
    ∀ (K J : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7891867750444299252918091980800) ec48127_9062_1_432 (ec48127_9062_1_870 K J) ec48127_9062_1_301 (ec48127_9062_1_828 K J) :=
  fun (K J : Real) ↦ ec48127_9062_1_872 K J ec48127_9062_1_301 (ec48127_9062_1_264 K J) (ec48127_9062_1_828 K J) (ec48127_9062_1_930 K J)

omit g in
theorem ec48127_9062_1_932 :
    ∀ (K J : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7891867750444299252918091980800) ec48127_9062_1_432 (ec48127_9062_1_870 K J) ec48127_9062_1_255 (ec48127_9062_1_818 K J) :=
  fun (K J : Real) ↦ ec48127_9062_1_872 K J ec48127_9062_1_255 (ec48127_9062_1_189 K J) (ec48127_9062_1_818 K J) (ec48127_9062_1_931 K J)

omit g in
theorem ec48127_9062_1_934 :
    ∀ (K J : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7891867750444299252918091980800) ec48127_9062_1_432 (ec48127_9062_1_870 K J) ec48127_9062_1_216 (ec48127_9062_1_795 K J) :=
  fun (K J : Real) ↦ ec48127_9062_1_872 K J ec48127_9062_1_216 (ec48127_9062_1_283 K J) (ec48127_9062_1_795 K J) (ec48127_9062_1_932 K J)

omit g in
theorem ec48127_9062_1_935 :
    ∀ (K J : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7891867750444299252918091980800) ec48127_9062_1_432 (ec48127_9062_1_870 K J) ec48127_9062_1_168 (ec48127_9062_1_782 K J) :=
  fun (K J : Real) ↦ ec48127_9062_1_872 K J ec48127_9062_1_168 ec48127_9062_1_359 (ec48127_9062_1_782 K J) (ec48127_9062_1_934 K J)

omit g in
theorem ec48127_9062_1_936 :
    ∀ (K J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_9062_1_874 K J) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec48127_9062_1_359) (Nat.mul (nat_lit 1) ec48127_9062_1_520) :=
  fun (K J : Real) ↦ ec48127_9062_1_881 K J ec48127_9062_1_359 ec48127_9062_1_520 (nat_lit 1) (ec48127_9062_1_875 K J ec48127_9062_1_168 ec48127_9062_1_359 (ec48127_9062_1_782 K J) (ec48127_9062_1_934 K J))

omit g in
theorem ec48127_9062_1_937 :
    ∀ (K J : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7891867750444299252918091980800) ec48127_9062_1_432 (ec48127_9062_1_870 K J) ec48127_9062_1_105 (ec48127_9062_1_771 K J) :=
  fun (K J : Real) ↦ ec48127_9062_1_872 K J ec48127_9062_1_105 ec48127_9062_1_131 (ec48127_9062_1_771 K J) (ec48127_9062_1_935 K J)

omit g in
theorem ec48127_9062_1_944 :
    ∀ (K J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7891867750444299252918091980800) ec48127_9062_1_432 (ec48127_9062_1_870 K J)) (ec48127_9062_1_564 K J) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_9062_1_432 ec48127_9062_1_72) :=
  fun (K J : Real) ↦ ec48127_9062_1_875 K J ec48127_9062_1_72 (ec48127_9062_1_564 K J) (ec48127_9062_1_712 K J) (ec48127_9062_1_937 K J)

omit g in
theorem ec48127_9062_1_945 :
    ∀ (K J : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7891867750444299252918091980800) ec48127_9062_1_432 (ec48127_9062_1_870 K J) ec48127_9062_1_72 (ec48127_9062_1_712 K J) :=
  fun (K J : Real) ↦ ec48127_9062_1_872 K J ec48127_9062_1_72 (ec48127_9062_1_564 K J) (ec48127_9062_1_712 K J) (ec48127_9062_1_937 K J)

omit g in
theorem ec48127_9062_1_946 :
    ∀ (K J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7891867750444299252918091980800) ec48127_9062_1_432 (ec48127_9062_1_870 K J)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec48127_9062_1_564 K J)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_9062_1_432 ec48127_9062_1_72) :=
  fun (K J : Real) ↦ ec48127_9062_1_871 K J ec48127_9062_1_72 (ec48127_9062_1_564 K J) (ec48127_9062_1_712 K J) (ec48127_9062_1_937 K J)

omit g in
theorem ec48127_9062_1_954 :
    ∀ (K J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7891867750444299252918091980800) ec48127_9062_1_432 (ec48127_9062_1_870 K J)) (ec48127_9062_1_680 K J) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_9062_1_432 ec48127_9062_1_21) :=
  fun (K J : Real) ↦ ec48127_9062_1_875 K J ec48127_9062_1_21 (ec48127_9062_1_680 K J) ec48127_9062_1_187 (ec48127_9062_1_945 K J)

omit g in
theorem ec48127_9062_1_955 :
    ∀ (K J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7891867750444299252918091980800) ec48127_9062_1_432 (ec48127_9062_1_870 K J)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec48127_9062_1_680 K J)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_9062_1_432 ec48127_9062_1_21) :=
  fun (K J : Real) ↦ ec48127_9062_1_871 K J ec48127_9062_1_21 (ec48127_9062_1_680 K J) ec48127_9062_1_187 (ec48127_9062_1_945 K J)

omit g in
theorem ec48127_9062_1_956 :
    ∀ (K J : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7891867750444299252918091980800) ec48127_9062_1_432 (ec48127_9062_1_870 K J) ec48127_9062_1_21 ec48127_9062_1_187 :=
  fun (K J : Real) ↦ ec48127_9062_1_872 K J ec48127_9062_1_21 (ec48127_9062_1_680 K J) ec48127_9062_1_187 (ec48127_9062_1_945 K J)

omit g in
theorem ec48127_9062_1_957 :
    ∀ (K J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_9062_1_874 K J) ec48127_9062_1_376 ec48127_9062_1_537 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_9062_1_874 K J) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48127_9062_1_564 K J) ec48127_9062_1_376) (Nat.add ec48127_9062_1_492 ec48127_9062_1_537) :=
  fun (K J : Real) ↦ ec48127_9062_1_876 K J (ec48127_9062_1_564 K J) ec48127_9062_1_376 ec48127_9062_1_492 ec48127_9062_1_537 (ec48127_9062_1_944 K J)

omit g in
theorem ec48127_9062_1_967 :
    ∀ (K J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7891867750444299252918091980800) ec48127_9062_1_432 (ec48127_9062_1_870 K J)) ec48127_9062_1_78 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_9062_1_432 (nat_lit 1)) :=
  fun (K J : Real) ↦ ec48127_9062_1_875 K J (nat_lit 1) ec48127_9062_1_78 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7891867750444299252918091980800)) (ec48127_9062_1_956 K J)

omit g in
theorem ec48127_9062_1_1010 :
    ∀ (K J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_9062_1_874 K J) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48127_9062_1_53 K) (ec48127_9062_1_34 J))) (Nat.add ec48127_9062_1_560 ec48127_9062_1_571) :=
  fun (K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec48127_9062_1_874 K J) (ec48127_9062_1_53 K) (ec48127_9062_1_34 J) ec48127_9062_1_560 ec48127_9062_1_571 (ec48127_9062_1_871 K J ec48127_9062_1_315 (ec48127_9062_1_53 K) (ec48127_9062_1_833 K J) (ec48127_9062_1_928 K J)) (ec48127_9062_1_871 K J ec48127_9062_1_341 (ec48127_9062_1_34 J) (ec48127_9062_1_850 K J) (ec48127_9062_1_925 K J))

omit g in
theorem ec48127_9062_1_1012 :
    ∀ (K J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_9062_1_874 K J) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48127_9062_1_564 K J) ec48127_9062_1_376) ec48127_9062_1_674 → @LT.lt.{0} Real Real.instLT (ec48127_9062_1_680 K J) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48127_9062_1_564 K J) ec48127_9062_1_376) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_874 K J) (Nat.add ec48127_9062_1_468 ec48127_9062_1_674) Bool.true :=
  fun (K J : Real) ↦ ec48127_9062_1_879 K J (ec48127_9062_1_680 K J) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48127_9062_1_564 K J) ec48127_9062_1_376) ec48127_9062_1_468 ec48127_9062_1_674 (ec48127_9062_1_955 K J)

omit g in
theorem ec48127_9062_1_1018 :
    ∀ (K J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_9062_1_874 K J) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec48127_9062_1_78) (Nat.mul (nat_lit 1048576) ec48127_9062_1_458) :=
  fun (K J : Real) ↦ ec48127_9062_1_888 K J (nat_lit 1048576) (ec48127_9062_1_967 K J)

omit g in
theorem ec48127_9062_1_1019 :
    ∀ (K J : Real), @LT.lt.{0} Real Real.instLT (ec48127_9062_1_679 K J) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec48127_9062_1_556 K J)) :=
  fun (K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 20) ec48127_9062_1_139 (ec48127_9062_1_786 K J) (Nat.add ec48127_9062_1_262 ec48127_9062_1_708) (ec48127_9062_1_679 K J) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec48127_9062_1_556 K J)) (ec48127_9062_1_182 ec48127_9062_1_22) (Nat.mul (nat_lit 2) ec48127_9062_1_326) (ec48127_9062_1_792 K J ec48127_9062_1_22 (ec48127_9062_1_679 K J) (ec48127_9062_1_310 K J) (ec48127_9062_1_899 K J)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec48127_9062_1_793 K J) (ec48127_9062_1_556 K J) ec48127_9062_1_326 (nat_lit 2) (ec48127_9062_1_794 K J ec48127_9062_1_96 (ec48127_9062_1_556 K J) (ec48127_9062_1_765 K J) (ec48127_9062_1_790 K J))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec48127_9062_1_797 K J ec48127_9062_1_262 ec48127_9062_1_708 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec48127_9062_1_793 K J) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec48127_9062_1_203 K J) (nat_lit 0) ec48127_9062_1_215 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec48127_9062_1_793 K J)) (ec48127_9062_1_792 K J (nat_lit 1) (ec48127_9062_1_203 K J) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) (ec48127_9062_1_901 K J)) (ec48127_9062_1_235 K J)) (ec48127_9062_1_797 K J ec48127_9062_1_562 ec48127_9062_1_557 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec48127_9062_1_793 K J) (ec48127_9062_1_679 K J) (ec48127_9062_1_424 K J (ec48127_9062_1_556 K J)) ec48127_9062_1_273 ec48127_9062_1_475 (ec48127_9062_1_794 K J ec48127_9062_1_22 (ec48127_9062_1_679 K J) (ec48127_9062_1_310 K J) (ec48127_9062_1_899 K J)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec48127_9062_1_793 K J) (ec48127_9062_1_413 K J) (ec48127_9062_1_556 K J) ec48127_9062_1_304 ec48127_9062_1_321 (ec48127_9062_1_792 K J ec48127_9062_1_50 (ec48127_9062_1_413 K J) (ec48127_9062_1_718 K J) (ec48127_9062_1_891 K J)) (ec48127_9062_1_890 K J)) (ec48127_9062_1_427 K J (ec48127_9062_1_556 K J))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec48127_9062_1_793 K J) (ec48127_9062_1_521 K J) (ec48127_9062_1_556 K J) ec48127_9062_1_415 ec48127_9062_1_321 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec48127_9062_1_793 K J) (ec48127_9062_1_413 K J) (ec48127_9062_1_203 K J) ec48127_9062_1_293 ec48127_9062_1_185 (ec48127_9062_1_794 K J ec48127_9062_1_50 (ec48127_9062_1_413 K J) (ec48127_9062_1_718 K J) (ec48127_9062_1_891 K J)) (ec48127_9062_1_794 K J (nat_lit 1) (ec48127_9062_1_203 K J) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) (ec48127_9062_1_901 K J))) (ec48127_9062_1_890 K J) (ec48127_9062_1_516 K J))))

omit g in
theorem ec48127_9062_1_1024 :
    ∀ (K J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_9062_1_874 K J) (ec48127_9062_1_264 K J) ec48127_9062_1_555 → @Eq.{1} Real (ec48127_9062_1_264 K J) (ec48127_9062_1_146 K J) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_874 K J) (Nat.add ec48127_9062_1_713 ec48127_9062_1_555) Bool.false :=
  fun (K J : Real) ↦ ec48127_9062_1_877 K J (ec48127_9062_1_146 K J) (ec48127_9062_1_264 K J) ec48127_9062_1_713 ec48127_9062_1_555 (ec48127_9062_1_1010 K J)

omit g in
theorem ec48127_9062_1_1028 :
    ∀ (K J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_9062_1_874 K J) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48127_9062_1_269 K J) ec48127_9062_1_376) (Nat.add ec48127_9062_1_600 ec48127_9062_1_537) :=
  fun (K J : Real) ↦ ec48127_9062_1_876 K J (ec48127_9062_1_269 K J) ec48127_9062_1_376 ec48127_9062_1_600 ec48127_9062_1_537 (ec48127_9062_1_875 K J ec48127_9062_1_397 (ec48127_9062_1_269 K J) (ec48127_9062_1_864 K J) (ec48127_9062_1_904 K J)) (ec48127_9062_1_936 K J)

omit g in
theorem ec48127_9062_1_1041 :
    ∀ (K J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7891867750444299252918091980800) ec48127_9062_1_432 (ec48127_9062_1_870 K J)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec48127_9062_1_564 K J)) (ec48127_9062_1_446 ec48127_9062_1_72) → ∀ (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 7891867750444299252918091980800) ec48127_9062_1_432 (Nat.add (Nat.add ec48127_9062_1_889 ec48127_9062_1_897) (Nat.mul (Nat.succ n) (Nat.add (ec48127_9062_1_446 ec48127_9062_1_72) (Nat.add ec48127_9062_1_600 ec48127_9062_1_537))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7891867750444299252918091980800) ec48127_9062_1_432 (ec48127_9062_1_870 K J)) (Nat.add ec48127_9062_1_889 ec48127_9062_1_897) Bool.true → @LT.lt.{0} Real Real.instLT (ec48127_9062_1_499 K J) (ec48127_9062_1_564 K J) :=
  fun (K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 7891867750444299252918091980800) ec48127_9062_1_432 (ec48127_9062_1_870 K J) (Nat.add ec48127_9062_1_889 ec48127_9062_1_897) (ec48127_9062_1_499 K J) (ec48127_9062_1_564 K J) (Nat.add ec48127_9062_1_600 ec48127_9062_1_537) (ec48127_9062_1_446 ec48127_9062_1_72) (ec48127_9062_1_1028 K J)

omit g in
theorem ec48127_9062_1_1057 :
    ∀ (K J : Real), @Eq.{1} Real (ec48127_9062_1_264 K J) (ec48127_9062_1_146 K J) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_874 K J) (Nat.add ec48127_9062_1_713 ec48127_9062_1_555) Bool.false :=
  fun (K J : Real) ↦ ec48127_9062_1_1024 K J (ec48127_9062_1_875 K J ec48127_9062_1_301 (ec48127_9062_1_264 K J) (ec48127_9062_1_828 K J) (ec48127_9062_1_930 K J))

omit g in
theorem ec48127_9062_1_1058 :
    ∀ (K J : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_874 K J) (Nat.add ec48127_9062_1_713 ec48127_9062_1_555) Bool.false :=
  fun (K J : Real) (hJ : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J) ↦ ec48127_9062_1_1057 K J (ec48127_9062_1_463 K J hJ)

omit g in
theorem ec48127_9062_1_1061 :
    ∀ (K J : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_874 K J) (Nat.mul (Nat.succ (nat_lit 417791999)) ec48127_9062_1_767) Bool.false :=
  fun (K J : Real) (hJ : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J) ↦ ec48127_9062_1_883 K J ec48127_9062_1_767 Bool.false (nat_lit 417791999) (ec48127_9062_1_1058 K J hJ)

omit g in
theorem ec48127_9062_1_1062 :
    ∀ (K J : Real), @LT.lt.{0} Real Real.instLT (ec48127_9062_1_283 K J) (ec48127_9062_1_680 K J) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_874 K J) (Nat.add ec48127_9062_1_534 ec48127_9062_1_471) Bool.true :=
  fun (K J : Real) ↦ ec48127_9062_1_879 K J (ec48127_9062_1_283 K J) (ec48127_9062_1_680 K J) ec48127_9062_1_534 ec48127_9062_1_471 (ec48127_9062_1_871 K J ec48127_9062_1_216 (ec48127_9062_1_283 K J) (ec48127_9062_1_795 K J) (ec48127_9062_1_932 K J)) (ec48127_9062_1_954 K J)

omit g in
theorem ec48127_9062_1_1064 :
    ∀ (K J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_9062_1_874 K J) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48127_9062_1_564 K J) ec48127_9062_1_376) (Nat.add ec48127_9062_1_492 ec48127_9062_1_537) :=
  fun (K J : Real) ↦ ec48127_9062_1_957 K J (ec48127_9062_1_936 K J)

omit g in
theorem ec48127_9062_1_1065 :
    ∀ (K J : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_874 K J) ec48127_9062_1_764 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_874 K J) (Nat.add ec48127_9062_1_769 ec48127_9062_1_764) (Bool.or Bool.false Bool.true) :=
  fun (K J : Real) (hJ : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J) ↦ ec48127_9062_1_878 K J ec48127_9062_1_769 ec48127_9062_1_764 Bool.false Bool.true (ec48127_9062_1_1061 K J hJ)

omit g in
theorem ec48127_9062_1_1079 :
    ∀ (K J : Real) (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 7891867750444299252918091980800) ec48127_9062_1_432 (Nat.add (Nat.add ec48127_9062_1_889 ec48127_9062_1_897) (Nat.mul (Nat.succ n) (Nat.add (ec48127_9062_1_446 ec48127_9062_1_72) (Nat.add ec48127_9062_1_600 ec48127_9062_1_537))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7891867750444299252918091980800) ec48127_9062_1_432 (ec48127_9062_1_870 K J)) (Nat.add ec48127_9062_1_889 ec48127_9062_1_897) Bool.true → @LT.lt.{0} Real Real.instLT (ec48127_9062_1_499 K J) (ec48127_9062_1_564 K J) :=
  fun (K J : Real) ↦ ec48127_9062_1_1041 K J (ec48127_9062_1_946 K J)

omit g in
theorem ec48127_9062_1_1080 :
    ∀ (K J : Real), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 7891867750444299252918091980800) ec48127_9062_1_432 (Nat.add (Nat.add ec48127_9062_1_889 ec48127_9062_1_897) (Nat.mul (Nat.succ (nat_lit 6399)) (Nat.add (ec48127_9062_1_446 ec48127_9062_1_72) (Nat.add ec48127_9062_1_600 ec48127_9062_1_537))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7891867750444299252918091980800) ec48127_9062_1_432 (ec48127_9062_1_870 K J)) (Nat.add ec48127_9062_1_889 ec48127_9062_1_897) Bool.true → @LT.lt.{0} Real Real.instLT (ec48127_9062_1_499 K J) (ec48127_9062_1_564 K J) :=
  fun (K J : Real) ↦ ec48127_9062_1_1079 K J (nat_lit 6399)

omit g in
theorem ec48127_9062_1_1081 :
    ∀ (K J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7891867750444299252918091980800) ec48127_9062_1_432 (ec48127_9062_1_870 K J)) (Nat.add ec48127_9062_1_889 ec48127_9062_1_897) Bool.true → @LT.lt.{0} Real Real.instLT (ec48127_9062_1_499 K J) (ec48127_9062_1_564 K J) :=
  fun (K J : Real) ↦ ec48127_9062_1_1080 K J (@Eq.refl.{1} Bool Bool.true)

omit g in
theorem ec48127_9062_1_1094 :
    ∀ (K J : Real), @LT.lt.{0} Real Real.instLT (ec48127_9062_1_680 K J) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48127_9062_1_564 K J) ec48127_9062_1_376) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_874 K J) (Nat.add ec48127_9062_1_468 ec48127_9062_1_674) Bool.true :=
  fun (K J : Real) ↦ ec48127_9062_1_1012 K J (ec48127_9062_1_1064 K J)

end Augmented

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing
end
end


