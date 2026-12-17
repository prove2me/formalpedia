-- Prove2me | Definitions.hex_15.hex_d9.Def_OAIQ844VE453
-- name    : OAIQ844VE453
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-17T00:56:06.46949+00:00
-- url     : https://prove2.me/theorems/15d9c590-2cfa-517f-a7ff-5922fd801a07
-- title:
--   Definitions bundle OAIQ844VE453 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 210 declarations of OpenAI's Lean: 172 definitions and 38 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_6895_1_1966`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_1001`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_1019`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_102`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_113`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_116`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_128`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_133`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_134`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_138`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_145`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_147`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_150`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_153`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_154`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_159`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_161`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_162`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_163`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_199`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_203`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_207`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_208`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_211`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_223`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_236`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_238`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_246`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_250`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_251`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_255`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_258`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_262`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_268`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_288`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_292`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_293`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_299`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_302`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_303` and 132 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_GluingCorrection`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/GluingCorrection.lean), [`EffectiveVojta_Jacobian_ShortRows`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ShortRows.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE446` and `OAIQ844VE447` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE461`, `OAIQ844VE462`, `OAIQ844VE463` and `OAIQ844VE464`.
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
import Definitions.hex_bb.hex_14.Def_OAIQ844VE446
import Definitions.hex_cb.hex_cf.Def_OAIQ844VE447

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_GluingCorrection
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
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

/-! ## Digit substitution -/

/-! ## Degree and energy bounds -/

variable (g : Scale B K H)
include g

/-! ## Single correction -/

/-! ## Correcting -/

omit g [Fact p.Prime] in
theorem ec73929_6895_1_1840 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) {a₁ a₂ : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p)} (f : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) → Prop), @Eq.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p)) a₁ a₂ → @Eq.{1} Prop (f a₁) (f a₂) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ @ec73929_6895_1_1777 B K H a p

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1966 :
    (p : Nat) → Fact (Nat.Prime p) → CommSemiring.{0} (ZMod p) :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1960 p ec_h0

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

/-! ## Lift -/

omit g in
@[reducible] noncomputable def ec27162_10641_1_83 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_10641_1_54

omit g in
@[reducible] noncomputable def ec27162_10641_1_86 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_10641_1_80

omit g in
@[reducible] noncomputable def ec27162_10641_1_88 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_10641_1_54

omit g in
@[reducible] noncomputable def ec27162_10641_1_92 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_10641_1_80

omit g in
@[reducible] noncomputable def ec27162_10641_1_96 :
    Nat :=
  ec27162_10641_1_88 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_10641_1_102 :
    Nat :=
  ec27162_10641_1_86 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_10641_1_113 :
    Nat :=
  ec27162_10641_1_83 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_10641_1_116 :
    Nat :=
  ec27162_10641_1_92 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_10641_1_128 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_10641_1_118

omit g in
@[reducible] noncomputable def ec27162_10641_1_133 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_10641_1_105

omit g in
@[reducible] noncomputable def ec27162_10641_1_134 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_10641_1_105

omit g in
@[reducible] noncomputable def ec27162_10641_1_138 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_10641_1_118

omit g in
@[reducible] noncomputable def ec27162_10641_1_145 :
    Nat :=
  ec27162_10641_1_83 ec27162_10641_1_5

omit g in
@[reducible] noncomputable def ec27162_10641_1_147 :
    Nat :=
  ec27162_10641_1_86 ec27162_10641_1_8

omit g in
@[reducible] noncomputable def ec27162_10641_1_150 :
    Nat :=
  ec27162_10641_1_138 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_10641_1_153 :
    Nat :=
  Nat.mul (nat_lit 69) ec27162_10641_1_96

omit g in
@[reducible] noncomputable def ec27162_10641_1_154 :
    Nat :=
  Nat.mul (nat_lit 594) ec27162_10641_1_116

omit g in
@[reducible] noncomputable def ec27162_10641_1_159 :
    Nat :=
  ec27162_10641_1_134 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_10641_1_161 :
    Nat :=
  Nat.add (nat_lit 0) ec27162_10641_1_113

omit g in
@[reducible] noncomputable def ec27162_10641_1_162 :
    Nat :=
  ec27162_10641_1_128 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_10641_1_163 :
    Nat :=
  Nat.add (nat_lit 0) ec27162_10641_1_102

omit g in
@[reducible] noncomputable def ec27162_10641_1_199 :
    Nat :=
  Nat.mul (nat_lit 100) ec27162_10641_1_145

omit g in
@[reducible] noncomputable def ec27162_10641_1_203 :
    Nat :=
  Nat.mul (nat_lit 256) ec27162_10641_1_147

omit g in
@[reducible] noncomputable def ec27162_10641_1_207 :
    Nat :=
  ec27162_10641_1_138 ec27162_10641_1_29

omit g in
@[reducible] noncomputable def ec27162_10641_1_208 :
    Nat :=
  ec27162_10641_1_134 ec27162_10641_1_25

omit g in
@[reducible] noncomputable def ec27162_10641_1_211 :
    Nat :=
  ec27162_10641_1_133 ec27162_10641_1_25

omit g in
@[reducible] noncomputable def ec27162_10641_1_223 :
    Nat :=
  Nat.add (nat_lit 0) ec27162_10641_1_150

omit g in
@[reducible] noncomputable def ec27162_10641_1_236 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 593)) ec27162_10641_1_163

omit g in
@[reducible] noncomputable def ec27162_10641_1_238 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 68)) ec27162_10641_1_161

omit g in
@[reducible] noncomputable def ec27162_10641_1_246 :
    Nat :=
  ec27162_10641_1_187 ec27162_10641_1_31

omit g in
@[reducible] noncomputable def ec27162_10641_1_250 :
    Nat :=
  ec27162_10641_1_128 ec27162_10641_1_63

omit g in
@[reducible] noncomputable def ec27162_10641_1_251 :
    Nat :=
  ec27162_10641_1_134 ec27162_10641_1_72

omit g in
@[reducible] noncomputable def ec27162_10641_1_255 :
    Nat :=
  ec27162_10641_1_133 ec27162_10641_1_72

omit g in
@[reducible] noncomputable def ec27162_10641_1_258 :
    Nat :=
  Nat.add (nat_lit 0) ec27162_10641_1_208

omit g in
@[reducible] noncomputable def ec27162_10641_1_262 :
    Nat :=
  Nat.mul (nat_lit 10) ec27162_10641_1_211

omit g in
@[reducible] noncomputable def ec27162_10641_1_268 :
    Nat :=
  ec27162_10641_1_138 ec27162_10641_1_63

omit g in
@[reducible] noncomputable def ec27162_10641_1_288 :
    Nat :=
  ec27162_10641_1_187 ec27162_10641_1_58

omit g in
@[reducible] noncomputable def ec27162_10641_1_292 :
    Nat :=
  Nat.add (nat_lit 0) ec27162_10641_1_251

omit g in
@[reducible] noncomputable def ec27162_10641_1_293 :
    Nat :=
  Nat.add (nat_lit 0) ec27162_10641_1_268

omit g in
@[reducible] noncomputable def ec27162_10641_1_299 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_10641_1_282

omit g in
@[reducible] noncomputable def ec27162_10641_1_302 :
    Nat :=
  ec27162_10641_1_18 ec27162_10641_1_258

omit g in
@[reducible] noncomputable def ec27162_10641_1_303 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_10641_1_282

omit g in
@[reducible] noncomputable def ec27162_10641_1_305 :
    Nat :=
  ec27162_10641_1_299 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_10641_1_307 :
    Nat :=
  Nat.mul (nat_lit 64) ec27162_10641_1_288

omit g in
@[reducible] noncomputable def ec27162_10641_1_310 :
    Nat :=
  ec27162_10641_1_303 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_10641_1_331 :
    Nat :=
  ec27162_10641_1_303 ec27162_10641_1_15

omit g in
@[reducible] noncomputable def ec27162_10641_1_335 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec27162_10641_1_305

omit g in
@[reducible] noncomputable def ec27162_10641_1_341 :
    Nat :=
  Nat.mul (nat_lit 70) ec27162_10641_1_310

omit g in
@[reducible] noncomputable def ec27162_10641_1_343 :
    Nat :=
  Nat.add (nat_lit 0) ec27162_10641_1_310

omit g in
@[reducible] noncomputable def ec27162_10641_1_346 :
    Nat :=
  Nat.add ec27162_10641_1_153 ec27162_10641_1_199

omit g in
@[reducible] noncomputable def ec27162_10641_1_352 :
    Nat :=
  ec27162_10641_1_299 ec27162_10641_1_62

omit g in
@[reducible] noncomputable def ec27162_10641_1_354 :
    Nat :=
  Nat.add ec27162_10641_1_154 ec27162_10641_1_203

omit g in
@[reducible] noncomputable def ec27162_10641_1_356 :
    Nat :=
  ec27162_10641_1_21 ec27162_10641_1_343

omit g in
@[reducible] noncomputable def ec27162_10641_1_359 :
    Nat :=
  Nat.add ec27162_10641_1_250 ec27162_10641_1_162

omit g in
@[reducible] noncomputable def ec27162_10641_1_362 :
    Nat :=
  ec27162_10641_1_299 ec27162_10641_1_117

omit g in
@[reducible] noncomputable def ec27162_10641_1_375 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_10641_1_360

omit g in
@[reducible] noncomputable def ec27162_10641_1_380 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_10641_1_363

omit g in
@[reducible] noncomputable def ec27162_10641_1_381 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_10641_1_360

omit g in
@[reducible] noncomputable def ec27162_10641_1_383 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_10641_1_363

omit g in
@[reducible] noncomputable def ec27162_10641_1_388 :
    Nat :=
  ec27162_10641_1_380 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_10641_1_389 :
    Nat :=
  ec27162_10641_1_375 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_10641_1_393 :
    Nat :=
  ec27162_10641_1_381 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_10641_1_404 :
    Nat :=
  Nat.mul (nat_lit 100) ec27162_10641_1_362

omit g in
@[reducible] noncomputable def ec27162_10641_1_405 :
    Nat :=
  ec27162_10641_1_383 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_10641_1_414 :
    Nat :=
  Nat.mul (nat_lit 65536) ec27162_10641_1_393

omit g in
@[reducible] noncomputable def ec27162_10641_1_418 :
    Nat :=
  Nat.mul (nat_lit 65536) ec27162_10641_1_405

omit g in
@[reducible] noncomputable def ec27162_10641_1_420 :
    Nat :=
  Nat.add ec27162_10641_1_262 ec27162_10641_1_255

omit g in
@[reducible] noncomputable def ec27162_10641_1_421 :
    Nat :=
  ec27162_10641_1_381 ec27162_10641_1_6

omit g in
@[reducible] noncomputable def ec27162_10641_1_428 :
    Nat :=
  ec27162_10641_1_380 ec27162_10641_1_35

omit g in
@[reducible] noncomputable def ec27162_10641_1_431 :
    Nat :=
  ec27162_10641_1_375 ec27162_10641_1_6

omit g in
@[reducible] noncomputable def ec27162_10641_1_439 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec27162_10641_1_428

omit g in
@[reducible] noncomputable def ec27162_10641_1_440 :
    Nat :=
  ec27162_10641_1_383 ec27162_10641_1_73

omit g in
@[reducible] noncomputable def ec27162_10641_1_441 :
    Nat :=
  ec27162_10641_1_380 ec27162_10641_1_73

omit g in
@[reducible] noncomputable def ec27162_10641_1_445 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec27162_10641_1_431

omit g in
@[reducible] noncomputable def ec27162_10641_1_447 :
    Nat :=
  ec27162_10641_1_375 ec27162_10641_1_55

omit g in
@[reducible] noncomputable def ec27162_10641_1_455 :
    Nat :=
  Nat.mul (nat_lit 70) ec27162_10641_1_431

omit g in
@[reducible] noncomputable def ec27162_10641_1_457 :
    Nat :=
  Nat.mul (nat_lit 10000000000) ec27162_10641_1_421

omit g in
@[reducible] noncomputable def ec27162_10641_1_459 :
    Nat :=
  Nat.add (nat_lit 0) ec27162_10641_1_431

omit g in
@[reducible] noncomputable def ec27162_10641_1_462 :
    Nat :=
  ec27162_10641_1_381 ec27162_10641_1_55

omit g in
@[reducible] noncomputable def ec27162_10641_1_472 :
    Nat :=
  ec27162_10641_1_380 ec27162_10641_1_103

omit g in
@[reducible] noncomputable def ec27162_10641_1_474 :
    Nat :=
  ec27162_10641_1_375 ec27162_10641_1_124

omit g in
@[reducible] noncomputable def ec27162_10641_1_475 :
    Nat :=
  ec27162_10641_1_381 ec27162_10641_1_124

omit g in
@[reducible] noncomputable def ec27162_10641_1_478 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 32767749970344959)) ec27162_10641_1_459

omit g in
@[reducible] noncomputable def ec27162_10641_1_486 :
    Nat :=
  ec27162_10641_1_381 ec27162_10641_1_166

omit g in
@[reducible] noncomputable def ec27162_10641_1_488 :
    Nat :=
  Nat.mul (nat_lit 2) ec27162_10641_1_472

omit g in
@[reducible] noncomputable def ec27162_10641_1_489 :
    Nat :=
  ec27162_10641_1_375 ec27162_10641_1_166

omit g in
@[reducible] noncomputable def ec27162_10641_1_491 :
    Nat :=
  Nat.mul (nat_lit 100) ec27162_10641_1_475

omit g in
@[reducible] noncomputable def ec27162_10641_1_497 :
    Nat :=
  Nat.mul (nat_lit 3) ec27162_10641_1_474

omit g in
@[reducible] noncomputable def ec27162_10641_1_506 :
    Nat :=
  Nat.add ec27162_10641_1_359 ec27162_10641_1_207

omit g in
@[reducible] noncomputable def ec27162_10641_1_508 :
    Nat :=
  ec27162_10641_1_375 ec27162_10641_1_192

omit g in
@[reducible] noncomputable def ec27162_10641_1_511 :
    Nat :=
  ec27162_10641_1_381 ec27162_10641_1_192

omit g in
@[reducible] noncomputable def ec27162_10641_1_513 :
    Nat :=
  ec27162_10641_1_380 ec27162_10641_1_224

omit g in
@[reducible] noncomputable def ec27162_10641_1_526 :
    Nat :=
  Nat.add ec27162_10641_1_420 ec27162_10641_1_159

omit g in
@[reducible] noncomputable def ec27162_10641_1_527 :
    Nat :=
  ec27162_10641_1_380 ec27162_10641_1_261

omit g in
@[reducible] noncomputable def ec27162_10641_1_534 :
    Nat :=
  ec27162_10641_1_383 ec27162_10641_1_261

omit g in
@[reducible] noncomputable def ec27162_10641_1_535 :
    Nat :=
  ec27162_10641_1_375 ec27162_10641_1_259

omit g in
theorem ec27162_10641_1_542 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48) ec27162_10641_1_105 ec27162_10641_1_451 ec27162_10641_1_105 ec27162_10641_1_451 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 48) ec27162_10641_1_105 ec27162_10641_1_451

omit g in
theorem ec27162_10641_1_543 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48) ec27162_10641_1_105 ec27162_10641_1_451 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48) ec27162_10641_1_105 ec27162_10641_1_451) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_10641_1_105 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 48) ec27162_10641_1_105 ec27162_10641_1_451

omit g in
theorem ec27162_10641_1_544 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48) ec27162_10641_1_105 ec27162_10641_1_451 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48) ec27162_10641_1_105 ec27162_10641_1_451 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 48) ec27162_10641_1_105 ec27162_10641_1_451

omit g in
theorem ec27162_10641_1_545 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48) ec27162_10641_1_105 ec27162_10641_1_451 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48) ec27162_10641_1_105 ec27162_10641_1_451) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_10641_1_105 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 48) ec27162_10641_1_105 ec27162_10641_1_451

omit g in
theorem ec27162_10641_1_550 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec27162_10641_1_548 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec27162_10641_1_548

omit g in
@[reducible] noncomputable def ec27162_10641_1_551 :
    Nat :=
  ec27162_10641_1_380 ec27162_10641_1_285

omit g in
@[reducible] noncomputable def ec27162_10641_1_554 :
    Nat :=
  ec27162_10641_1_375 ec27162_10641_1_283

omit g in
@[reducible] noncomputable def ec27162_10641_1_555 :
    Nat :=
  ec27162_10641_1_381 ec27162_10641_1_283

omit g in
@[reducible] noncomputable def ec27162_10641_1_557 :
    Nat :=
  ec27162_10641_1_383 ec27162_10641_1_285

omit g in
theorem ec27162_10641_1_559 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec27162_10641_1_548 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec27162_10641_1_548 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec27162_10641_1_548 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec27162_10641_1_548

omit g in
@[reducible] noncomputable def ec27162_10641_1_563 :
    Nat :=
  ec27162_10641_1_383 ec27162_10641_1_313

omit g in
@[reducible] noncomputable def ec27162_10641_1_564 :
    Nat :=
  Nat.add ec27162_10641_1_352 ec27162_10641_1_331

omit g in
@[reducible] noncomputable def ec27162_10641_1_570 :
    Nat :=
  ec27162_10641_1_375 ec27162_10641_1_311

omit g in
@[reducible] noncomputable def ec27162_10641_1_571 :
    Nat :=
  ec27162_10641_1_380 ec27162_10641_1_313

omit g in
@[reducible] noncomputable def ec27162_10641_1_573 :
    Nat :=
  ec27162_10641_1_381 ec27162_10641_1_311

omit g in
theorem ec27162_10641_1_574 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3400) ec27162_10641_1_80 ec27162_10641_1_510 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3400) ec27162_10641_1_80 ec27162_10641_1_510) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_10641_1_80 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 3400) ec27162_10641_1_80 ec27162_10641_1_510

omit g in
theorem ec27162_10641_1_575 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3400) ec27162_10641_1_80 ec27162_10641_1_510 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3400) ec27162_10641_1_80 ec27162_10641_1_510) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_10641_1_80 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 3400) ec27162_10641_1_80 ec27162_10641_1_510

omit g in
theorem ec27162_10641_1_576 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3400) ec27162_10641_1_80 ec27162_10641_1_510 ec27162_10641_1_80 ec27162_10641_1_510 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 3400) ec27162_10641_1_80 ec27162_10641_1_510

omit g in
@[reducible] noncomputable def ec27162_10641_1_580 :
    Nat :=
  ec27162_10641_1_381 ec27162_10641_1_338

omit g in
@[reducible] noncomputable def ec27162_10641_1_583 :
    Nat :=
  ec27162_10641_1_383 ec27162_10641_1_328

omit g in
theorem ec27162_10641_1_586 :
    ∀ (B K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec27162_10641_1_118 (ec27162_10641_1_502 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec27162_10641_1_118 (ec27162_10641_1_502 B K) d t :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) ec27162_10641_1_118 (ec27162_10641_1_502 B K)

omit g in
theorem ec27162_10641_1_590 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec27162_10641_1_118 (ec27162_10641_1_502 B K) ec27162_10641_1_118 (ec27162_10641_1_502 B K) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec27162_10641_1_118 (ec27162_10641_1_502 B K)

omit g in
theorem ec27162_10641_1_591 :
    ∀ (B K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec27162_10641_1_118 (ec27162_10641_1_502 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec27162_10641_1_118 (ec27162_10641_1_502 B K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_10641_1_118 d) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) ec27162_10641_1_118 (ec27162_10641_1_502 B K)

omit g in
@[reducible] noncomputable def ec27162_10641_1_592 :
    Nat :=
  ec27162_10641_1_375 ec27162_10641_1_338

omit g in
theorem ec27162_10641_1_593 :
    ∀ (B K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec27162_10641_1_118 (ec27162_10641_1_502 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec27162_10641_1_118 (ec27162_10641_1_502 B K)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_10641_1_118 d) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec27162_10641_1_118 (ec27162_10641_1_502 B K)

omit g in
theorem ec27162_10641_1_595 :
    ∀ (B K : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_587 B K) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_587 B K) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_587 B K) (Nat.add k l) (Bool.or s t) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec27162_10641_1_587 B K)

omit g in
theorem ec27162_10641_1_597 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec27162_10641_1_54 ec27162_10641_1_538 ec27162_10641_1_54 ec27162_10641_1_538 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 676) ec27162_10641_1_54 ec27162_10641_1_538

omit g in
theorem ec27162_10641_1_598 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec27162_10641_1_54 ec27162_10641_1_538 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676) ec27162_10641_1_54 ec27162_10641_1_538) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_10641_1_54 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 676) ec27162_10641_1_54 ec27162_10641_1_538

omit g in
theorem ec27162_10641_1_600 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec27162_10641_1_54 ec27162_10641_1_538 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676) ec27162_10641_1_54 ec27162_10641_1_538) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_10641_1_54 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 676) ec27162_10641_1_54 ec27162_10641_1_538

omit g in
theorem ec27162_10641_1_601 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec27162_10641_1_66 ec27162_10641_1_540 ec27162_10641_1_66 ec27162_10641_1_540 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 680) ec27162_10641_1_66 ec27162_10641_1_540

omit g in
theorem ec27162_10641_1_603 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec27162_10641_1_66 ec27162_10641_1_540 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec27162_10641_1_66 ec27162_10641_1_540) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_10641_1_66 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 680) ec27162_10641_1_66 ec27162_10641_1_540

omit g in
theorem ec27162_10641_1_605 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_10641_1_587 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec27162_10641_1_587 B K)

omit g in
theorem ec27162_10641_1_606 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec27162_10641_1_66 ec27162_10641_1_540 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec27162_10641_1_66 ec27162_10641_1_540) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_10641_1_66 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 680) ec27162_10641_1_66 ec27162_10641_1_540

omit g in
@[reducible] noncomputable def ec27162_10641_1_607 :
    Nat :=
  ec27162_10641_1_9 ec27162_10641_1_564

omit g in
@[reducible] noncomputable def ec27162_10641_1_610 :
    Nat :=
  ec27162_10641_1_380 ec27162_10641_1_351

omit g in
theorem ec27162_10641_1_612 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec27162_10641_1_596 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec27162_10641_1_596 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec27162_10641_1_596

omit g in
@[reducible] noncomputable def ec27162_10641_1_613 :
    Nat :=
  Nat.add ec27162_10641_1_404 ec27162_10641_1_341

omit g in
@[reducible] noncomputable def ec27162_10641_1_614 :
    Nat :=
  ec27162_10641_1_383 ec27162_10641_1_351

omit g in
@[reducible] noncomputable def ec27162_10641_1_616 :
    Nat :=
  ec27162_10641_1_375 ec27162_10641_1_355

omit g in
theorem ec27162_10641_1_617 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec27162_10641_1_596 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec27162_10641_1_596 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec27162_10641_1_596

omit g in
@[reducible] noncomputable def ec27162_10641_1_618 :
    Nat :=
  ec27162_10641_1_381 ec27162_10641_1_355

omit g in
@[reducible] noncomputable def ec27162_10641_1_625 :
    Nat :=
  Nat.mul (nat_lit 2) ec27162_10641_1_614

omit g in
@[reducible] noncomputable def ec27162_10641_1_628 :
    Nat :=
  Nat.add ec27162_10641_1_223 ec27162_10641_1_506

omit g in
@[reducible] noncomputable def ec27162_10641_1_630 :
    Nat :=
  Nat.mul (nat_lit 2) ec27162_10641_1_618

omit g in
@[reducible] noncomputable def ec27162_10641_1_637 :
    Nat :=
  Nat.add ec27162_10641_1_500 ec27162_10641_1_300

omit g in
@[reducible] noncomputable def ec27162_10641_1_644 :
    Nat :=
  Nat.add ec27162_10641_1_292 ec27162_10641_1_526

omit g in
@[reducible] noncomputable def ec27162_10641_1_682 :
    Nat :=
  Nat.add ec27162_10641_1_491 ec27162_10641_1_455

omit g in
@[reducible] noncomputable def ec27162_10641_1_683 :
    Nat :=
  Nat.add ec27162_10641_1_441 ec27162_10641_1_488

omit g in
@[reducible] noncomputable def ec27162_10641_1_686 :
    Nat :=
  Nat.add ec27162_10641_1_457 ec27162_10641_1_489

omit g in
@[reducible] noncomputable def ec27162_10641_1_692 :
    Nat :=
  Nat.add ec27162_10641_1_513 ec27162_10641_1_439

omit g in
@[reducible] noncomputable def ec27162_10641_1_693 :
    Nat :=
  Nat.add ec27162_10641_1_508 ec27162_10641_1_445

omit g in
@[reducible] noncomputable def ec27162_10641_1_695 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 49151)) ec27162_10641_1_682

omit g in
@[reducible] noncomputable def ec27162_10641_1_697 :
    Nat :=
  ec27162_10641_1_23 ec27162_10641_1_686

omit g in
@[reducible] noncomputable def ec27162_10641_1_699 :
    Nat :=
  Nat.add ec27162_10641_1_388 ec27162_10641_1_571

omit g in
@[reducible] noncomputable def ec27162_10641_1_701 :
    Nat :=
  Nat.add ec27162_10641_1_389 ec27162_10641_1_570

omit g in
@[reducible] noncomputable def ec27162_10641_1_706 :
    Nat :=
  Nat.add ec27162_10641_1_486 ec27162_10641_1_508

omit g in
@[reducible] noncomputable def ec27162_10641_1_714 :
    Nat :=
  ec27162_10641_1_23 ec27162_10641_1_706

omit g in
@[reducible] noncomputable def ec27162_10641_1_730 :
    Nat :=
  Nat.add ec27162_10641_1_511 ec27162_10641_1_592

omit g in
@[reducible] noncomputable def ec27162_10641_1_733 :
    Nat :=
  Nat.add ec27162_10641_1_557 ec27162_10641_1_563

omit g in
@[reducible] noncomputable def ec27162_10641_1_735 :
    Nat :=
  Nat.add ec27162_10641_1_555 ec27162_10641_1_573

omit g in
@[reducible] noncomputable def ec27162_10641_1_738 :
    Nat :=
  ec27162_10641_1_10 ec27162_10641_1_730

omit g in
@[reducible] noncomputable def ec27162_10641_1_750 :
    Nat :=
  Nat.add ec27162_10641_1_625 ec27162_10641_1_551

omit g in
@[reducible] noncomputable def ec27162_10641_1_751 :
    Nat :=
  Nat.add ec27162_10641_1_630 ec27162_10641_1_554

omit g in
@[reducible] noncomputable def ec27162_10641_1_754 :
    Nat :=
  Nat.add ec27162_10641_1_583 ec27162_10641_1_610

omit g in
@[reducible] noncomputable def ec27162_10641_1_756 :
    Nat :=
  Nat.add ec27162_10641_1_580 ec27162_10641_1_616

omit g in
@[reducible] noncomputable def ec27162_10641_1_758 :
    Nat :=
  ec27162_10641_1_22 ec27162_10641_1_750

omit g in
@[reducible] noncomputable def ec27162_10641_1_759 :
    Nat :=
  Nat.add ec27162_10641_1_613 ec27162_10641_1_607

omit g in
@[reducible] noncomputable def ec27162_10641_1_761 :
    Nat :=
  ec27162_10641_1_22 ec27162_10641_1_751

omit g in
@[reducible] noncomputable def ec27162_10641_1_765 :
    Nat :=
  ec27162_10641_1_10 ec27162_10641_1_756

omit g in
@[reducible] noncomputable def ec27162_10641_1_766 :
    Nat :=
  ec27162_10641_1_10 ec27162_10641_1_754

omit g in
@[reducible] noncomputable def ec27162_10641_1_767 :
    Nat :=
  Nat.add ec27162_10641_1_418 ec27162_10641_1_692

omit g in
@[reducible] noncomputable def ec27162_10641_1_769 :
    Nat :=
  Nat.add ec27162_10641_1_414 ec27162_10641_1_693

omit g in
@[reducible] noncomputable def ec27162_10641_1_782 :
    Nat :=
  ec27162_10641_1_27 ec27162_10641_1_769

omit g in
@[reducible] noncomputable def ec27162_10641_1_783 :
    Nat :=
  ec27162_10641_1_27 ec27162_10641_1_767

omit g in
@[reducible] noncomputable def ec27162_10641_1_784 :
    Nat :=
  Nat.add ec27162_10641_1_462 ec27162_10641_1_701

omit g in
@[reducible] noncomputable def ec27162_10641_1_785 :
    Nat :=
  Nat.add ec27162_10641_1_440 ec27162_10641_1_699

omit g in
@[reducible] noncomputable def ec27162_10641_1_791 :
    Nat :=
  ec27162_10641_1_22 ec27162_10641_1_785

omit g in
@[reducible] noncomputable def ec27162_10641_1_795 :
    Nat :=
  ec27162_10641_1_22 ec27162_10641_1_784

omit g in
theorem ec27162_10641_1_798 :
    ∀ (K J x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_10641_1_790 K J) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_10641_1_790 K J) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec27162_10641_1_790 K J)

omit g in
@[reducible] noncomputable def ec27162_10641_1_800 :
    Nat :=
  Nat.add ec27162_10641_1_534 ec27162_10641_1_683

omit g in
theorem ec27162_10641_1_803 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48) ec27162_10641_1_105 ec27162_10641_1_451 ec27162_10641_1_72 ec27162_10641_1_322 :=
  ec27162_10641_1_544 ec27162_10641_1_72 ec27162_10641_1_48 ec27162_10641_1_322 ec27162_10641_1_542

omit g in
@[reducible] noncomputable def ec27162_10641_1_805 :
    Nat :=
  ec27162_10641_1_22 ec27162_10641_1_800

omit g in
@[reducible] noncomputable def ec27162_10641_1_806 :
    Nat :=
  Nat.add ec27162_10641_1_714 ec27162_10641_1_478

omit g in
@[reducible] noncomputable def ec27162_10641_1_814 :
    Nat :=
  Nat.add ec27162_10641_1_356 ec27162_10641_1_759

omit g in
theorem ec27162_10641_1_820 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3400) ec27162_10641_1_80 ec27162_10641_1_510 ec27162_10641_1_8 ec27162_10641_1_408 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 3400) ec27162_10641_1_80 ec27162_10641_1_510 ec27162_10641_1_8 ec27162_10641_1_46 ec27162_10641_1_408 ec27162_10641_1_576

omit g in
theorem ec27162_10641_1_825 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec27162_10641_1_118 (ec27162_10641_1_502 B K) ec27162_10641_1_63 (ec27162_10641_1_376 B K) :=
  fun (B K : Real) ↦ ec27162_10641_1_586 B K ec27162_10641_1_63 (ec27162_10641_1_38 K) (ec27162_10641_1_376 B K) (ec27162_10641_1_590 B K)

omit g in
@[reducible] noncomputable def ec27162_10641_1_826 :
    Nat :=
  Nat.add ec27162_10641_1_733 ec27162_10641_1_527

omit g in
@[reducible] noncomputable def ec27162_10641_1_828 :
    Nat :=
  Nat.add ec27162_10641_1_735 ec27162_10641_1_535

omit g in
@[reducible] noncomputable def ec27162_10641_1_831 :
    Nat :=
  ec27162_10641_1_22 ec27162_10641_1_828

omit g in
@[reducible] noncomputable def ec27162_10641_1_832 :
    Nat :=
  ec27162_10641_1_22 ec27162_10641_1_826

omit g in
theorem ec27162_10641_1_833 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec27162_10641_1_66 ec27162_10641_1_540 ec27162_10641_1_30 ec27162_10641_1_217 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 680) ec27162_10641_1_66 ec27162_10641_1_540 ec27162_10641_1_30 ec27162_10641_1_347 ec27162_10641_1_217 ec27162_10641_1_601

omit g in
theorem ec27162_10641_1_834 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec27162_10641_1_54 ec27162_10641_1_538 ec27162_10641_1_5 ec27162_10641_1_226 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 676) ec27162_10641_1_54 ec27162_10641_1_538 ec27162_10641_1_5 ec27162_10641_1_347 ec27162_10641_1_226 ec27162_10641_1_597

omit g in
@[reducible] noncomputable def ec27162_10641_1_853 :
    Nat :=
  Nat.add ec27162_10641_1_697 ec27162_10641_1_738

omit g in
theorem ec27162_10641_1_860 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48) ec27162_10641_1_105 ec27162_10641_1_451 ec27162_10641_1_25 ec27162_10641_1_165 :=
  ec27162_10641_1_544 ec27162_10641_1_25 ec27162_10641_1_39 ec27162_10641_1_165 ec27162_10641_1_803

omit g in
theorem ec27162_10641_1_874 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec27162_10641_1_118 (ec27162_10641_1_502 B K) ec27162_10641_1_29 (ec27162_10641_1_131 B) :=
  fun (B K : Real) ↦ ec27162_10641_1_586 B K ec27162_10641_1_29 (ec27162_10641_1_229 B K) (ec27162_10641_1_131 B) (ec27162_10641_1_825 B K)

omit g in
@[reducible] noncomputable def ec27162_10641_1_875 :
    Nat :=
  Nat.add ec27162_10641_1_761 ec27162_10641_1_765

omit g in
@[reducible] noncomputable def ec27162_10641_1_876 :
    Nat :=
  Nat.add ec27162_10641_1_766 ec27162_10641_1_783

omit g in
theorem ec27162_10641_1_887 :
    ∀ (B K J : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3689348814741910326400) ec27162_10641_1_282 (ec27162_10641_1_878 B K J) ec27162_10641_1_282 (ec27162_10641_1_878 B K J) :=
  fun (B K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 3689348814741910326400) ec27162_10641_1_282 (ec27162_10641_1_878 B K J)

omit g in
theorem ec27162_10641_1_889 :
    ∀ (B K J : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_888 B K J) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_888 B K J) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_888 B K J) (Nat.add k l) (Bool.or s t) :=
  fun (B K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec27162_10641_1_888 B K J)

omit g in
theorem ec27162_10641_1_890 :
    ∀ (B K J x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_10641_1_888 B K J) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_10641_1_888 B K J) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (B K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec27162_10641_1_888 B K J)

omit g in
theorem ec27162_10641_1_891 :
    ∀ (B K J x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_10641_1_888 B K J) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_10641_1_888 B K J) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_888 B K J) (Nat.add k l) Bool.true :=
  fun (B K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec27162_10641_1_888 B K J)

omit g in
theorem ec27162_10641_1_893 :
    ∀ (B K J : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_888 B K J) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_888 B K J) (Nat.mul (Nat.succ n) k) s :=
  fun (B K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec27162_10641_1_888 B K J)

omit g in
theorem ec27162_10641_1_894 :
    ∀ (B K J x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_10641_1_888 B K J) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_10641_1_888 B K J) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (B K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec27162_10641_1_888 B K J)

omit g in
@[reducible] noncomputable def ec27162_10641_1_897 :
    Nat :=
  Nat.add ec27162_10641_1_695 ec27162_10641_1_853

omit g in
@[reducible] noncomputable def ec27162_10641_1_902 :
    Nat :=
  Nat.add ec27162_10641_1_795 ec27162_10641_1_831

omit g in
@[reducible] noncomputable def ec27162_10641_1_904 :
    Nat :=
  Nat.add ec27162_10641_1_832 ec27162_10641_1_805

omit g in
@[reducible] noncomputable def ec27162_10641_1_933 :
    Nat :=
  Nat.add ec27162_10641_1_758 ec27162_10641_1_876

omit g in
@[reducible] noncomputable def ec27162_10641_1_970 :
    Nat :=
  Nat.add ec27162_10641_1_782 ec27162_10641_1_902

omit g in
@[reducible] noncomputable def ec27162_10641_1_971 :
    Nat :=
  Nat.add ec27162_10641_1_806 ec27162_10641_1_897

omit g in
@[reducible] noncomputable def ec27162_10641_1_973 :
    Nat :=
  Nat.add ec27162_10641_1_791 ec27162_10641_1_904

omit g in
@[reducible] noncomputable def ec27162_10641_1_1001 :
    Nat :=
  Nat.add ec27162_10641_1_875 ec27162_10641_1_970

omit g in
@[reducible] noncomputable def ec27162_10641_1_1019 :
    Nat :=
  Nat.add ec27162_10641_1_933 ec27162_10641_1_973

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation
end
end


