-- Prove2me | Definitions.hex_25.hex_01.Def_OAIQ844VE439
-- name    : OAIQ844VE439
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-17T00:01:20.271787+00:00
-- url     : https://prove2.me/theorems/2501a6b5-ccf9-594f-bad9-f5e071fd74be
-- title:
--   Definitions bundle OAIQ844VE439 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 191 declarations of OpenAI's Lean: 186 definitions and 5 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_1000`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_1018`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_1020`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_103`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_1032`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_108`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_114`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_117`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_122`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_123`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_124`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_146`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_15`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_157`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_158`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_16`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_166`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_17`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_170`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_192`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_194`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_224`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_231`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_247`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_252`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_259`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_26`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_261`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_283`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_29`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_294`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_30`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_304`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_31`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_327`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_353`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_361`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_376`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_377`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_4` and 146 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_GluingCorrection`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/GluingCorrection.lean), [`EffectiveVojta_Jacobian_ShortRows`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ShortRows.lean), [`EffectiveVojta_Obstruction_PaddedPath`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/PaddedPath.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE434`, `OAIQ844VE435` and `OAIQ844VE436` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE445`, `OAIQ844VE446` and `OAIQ844VE447`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Pointwise.Set.ListOfFn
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
import Mathlib.Algebra.Polynomial.Taylor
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
import Mathlib.Analysis.Normed.Ring.Basic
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
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Sym.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.LinearAlgebra.Matrix.Kronecker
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
import Mathlib.Tactic.GCongr
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_50.hex_7d.Def_OAIQ844VE434
import Definitions.hex_1c.hex_12.Def_OAIQ844VE435
import Definitions.hex_c8.hex_72.Def_OAIQ844VE436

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
theorem ec73929_6895_1_1716 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) {a₁ a₂ : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)} (f : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → Prop), @Eq.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) a₁ a₂ → @Eq.{1} Prop (f a₁) (f a₂) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ @ec73929_6895_1_1610 B K H a p ec_h0

omit g [Fact p.Prime] in
theorem ec73929_6895_1_1780 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) {a₁ a₂ : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)} (f : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → Prop), @Eq.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) a₁ a₂ → @Eq.{1} Prop (f a₁) (f a₂) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ @ec73929_6895_1_1716 B K H a p ec_h0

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
@[reducible] noncomputable def ec27162_10641_1_4 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_10641_1_5 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_10641_1_8 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3400) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_10641_1_15 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3689348814741910326400) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_10641_1_16 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3689348814741910328000) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_10641_1_17 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_10641_1_26 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_10641_1_29 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_10641_1_30 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_10641_1_31 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 800000002640) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_10641_1_55 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 131071000104857500) ec27162_10641_1_6

omit g in
@[reducible] noncomputable def ec27162_10641_1_58 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 800000002640) ec27162_10641_1_31

omit g in
@[reducible] noncomputable def ec27162_10641_1_62 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3689348814741910326400) ec27162_10641_1_15

omit g in
@[reducible] noncomputable def ec27162_10641_1_63 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec27162_10641_1_29

omit g in
@[reducible] noncomputable def ec27162_10641_1_68 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3689348814741910328000) ec27162_10641_1_16

omit g in
@[reducible] noncomputable def ec27162_10641_1_72 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48) ec27162_10641_1_25

omit g in
@[reducible] noncomputable def ec27162_10641_1_73 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 131071000098303900) ec27162_10641_1_35

omit g in
@[reducible] noncomputable def ec27162_10641_1_74 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) ec27162_10641_1_17

omit g in
@[reducible] noncomputable def ec27162_10641_1_77 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec27162_10641_1_26

omit g in
@[reducible] noncomputable def ec27162_10641_1_103 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 131071000098303900) ec27162_10641_1_73

omit g in
@[reducible] noncomputable def ec27162_10641_1_108 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 80000000012) ec27162_10641_1_75

omit g in
@[reducible] noncomputable def ec27162_10641_1_114 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 800000002640) ec27162_10641_1_58

omit g in
@[reducible] noncomputable def ec27162_10641_1_117 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3689348814741910326400) ec27162_10641_1_62

omit g in
@[reducible] noncomputable def ec27162_10641_1_122 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec27162_10641_1_77

omit g in
@[reducible] noncomputable def ec27162_10641_1_123 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3689348814741910328000) ec27162_10641_1_68

omit g in
@[reducible] noncomputable def ec27162_10641_1_124 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 131071000104857500) ec27162_10641_1_55

omit g in
@[reducible] noncomputable def ec27162_10641_1_146 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3689348814741910328000) ec27162_10641_1_123

omit g in
@[reducible] noncomputable def ec27162_10641_1_157 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 131071000098303900) ec27162_10641_1_103

omit g in
@[reducible] noncomputable def ec27162_10641_1_158 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec27162_10641_1_122

omit g in
@[reducible] noncomputable def ec27162_10641_1_166 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 131071000104857500) ec27162_10641_1_124

omit g in
@[reducible] noncomputable def ec27162_10641_1_170 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3689348814741910326400) ec27162_10641_1_117

omit g in
@[reducible] noncomputable def ec27162_10641_1_192 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 131071000104857500) ec27162_10641_1_166

omit g in
@[reducible] noncomputable def ec27162_10641_1_194 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3689348814741910328000) ec27162_10641_1_146

omit g in
@[reducible] noncomputable def ec27162_10641_1_224 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 131071000098303900) ec27162_10641_1_157

omit g in
@[reducible] noncomputable def ec27162_10641_1_231 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3689348814741910326400) ec27162_10641_1_170

omit g in
@[reducible] noncomputable def ec27162_10641_1_247 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3689348814741910326400) ec27162_10641_1_231

omit g in
@[reducible] noncomputable def ec27162_10641_1_252 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32767000055705500) ec27162_10641_1_219

omit g in
@[reducible] noncomputable def ec27162_10641_1_259 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 131071000104857500) ec27162_10641_1_192

omit g in
@[reducible] noncomputable def ec27162_10641_1_261 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 131071000098303900) ec27162_10641_1_224

omit g in
@[reducible] noncomputable def ec27162_10641_1_283 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 131071000104857500) ec27162_10641_1_259

omit g in
@[reducible] noncomputable def ec27162_10641_1_294 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32767000055705500) ec27162_10641_1_252

omit g in
@[reducible] noncomputable def ec27162_10641_1_304 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32767000055705500) ec27162_10641_1_294

omit g in
@[reducible] noncomputable def ec27162_10641_1_327 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32767000055705500) ec27162_10641_1_304

omit g in
@[reducible] noncomputable def ec27162_10641_1_353 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32767000055705500) ec27162_10641_1_327

omit g in
@[reducible] noncomputable def ec27162_10641_1_361 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32767000055705500) ec27162_10641_1_353

omit g in
@[reducible] noncomputable def ec27162_10641_1_376 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec27162_10641_1_29) :=
  fun (B K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec27162_10641_1_29 (ec27162_10641_1_229 B K) (ec27162_10641_1_131 B)

omit g in
@[reducible] noncomputable def ec27162_10641_1_377 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 800000002640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 800000002640) ec27162_10641_1_31) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 800000002640) ec27162_10641_1_31 ec27162_10641_1_137 ec27162_10641_1_197

omit g in
@[reducible] noncomputable def ec27162_10641_1_403 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32767000055705500) ec27162_10641_1_361

omit g in
@[reducible] noncomputable def ec27162_10641_1_408 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3400) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3400) (nat_lit 1) ec27162_10641_1_347 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3400))

omit g in
@[reducible] noncomputable def ec27162_10641_1_422 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32767000055705500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32767000055705500) ec27162_10641_1_2) :=
  fun (B J : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32767000055705500) ec27162_10641_1_2 (ec27162_10641_1_218 B J) ec27162_10641_1_193

omit g in
@[reducible] noncomputable def ec27162_10641_1_426 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32767000055705500) ec27162_10641_1_403

omit g in
@[reducible] noncomputable def ec27162_10641_1_448 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32767000055705500) ec27162_10641_1_426

omit g in
@[reducible] noncomputable def ec27162_10641_1_451 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48) ec27162_10641_1_72) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48) ec27162_10641_1_72 ec27162_10641_1_48 ec27162_10641_1_322

omit g in
@[reducible] noncomputable def ec27162_10641_1_468 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32767000055705500) ec27162_10641_1_448

omit g in
@[reducible] noncomputable def ec27162_10641_1_476 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_10641_1_468

omit g in
@[reducible] noncomputable def ec27162_10641_1_477 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) (nat_lit 1)) :=
  fun (B J : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) (nat_lit 1) (ec27162_10641_1_432 B J) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 28))

omit g in
@[reducible] noncomputable def ec27162_10641_1_481 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_10641_1_468

omit g in
@[reducible] noncomputable def ec27162_10641_1_483 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)) :=
  fun (B J : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) (nat_lit 1) (ec27162_10641_1_432 B J) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20))

omit g in
@[reducible] noncomputable def ec27162_10641_1_493 :
    Nat :=
  ec27162_10641_1_476 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_10641_1_495 :
    Nat :=
  ec27162_10641_1_481 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_10641_1_502 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec27162_10641_1_63) :=
  fun (B K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec27162_10641_1_63 (ec27162_10641_1_38 K) (ec27162_10641_1_376 B K)

omit g in
@[reducible] noncomputable def ec27162_10641_1_505 :
    Nat :=
  ec27162_10641_1_481 ec27162_10641_1_2

omit g in
@[reducible] noncomputable def ec27162_10641_1_507 :
    Nat :=
  Nat.mul (nat_lit 10000000000) ec27162_10641_1_493

omit g in
@[reducible] noncomputable def ec27162_10641_1_509 :
    Nat :=
  ec27162_10641_1_476 ec27162_10641_1_2

omit g in
@[reducible] noncomputable def ec27162_10641_1_510 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3400) ec27162_10641_1_8) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3400) ec27162_10641_1_8 ec27162_10641_1_46 ec27162_10641_1_408

omit g in
@[reducible] noncomputable def ec27162_10641_1_515 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec27162_10641_1_495

omit g in
@[reducible] noncomputable def ec27162_10641_1_517 :
    Nat :=
  Nat.mul (nat_lit 70) ec27162_10641_1_495

omit g in
@[reducible] noncomputable def ec27162_10641_1_518 :
    Nat :=
  Nat.add (nat_lit 0) ec27162_10641_1_495

omit g in
@[reducible] noncomputable def ec27162_10641_1_521 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 80000000012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 80000000012) ec27162_10641_1_24) :=
  fun (K : Real) ↦ ec27162_10641_1_69 (ec27162_10641_1_344 K) ec27162_10641_1_202

omit g in
@[reducible] noncomputable def ec27162_10641_1_532 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 131071000098303900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 131071000098303900) ec27162_10641_1_73) :=
  fun (B J : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 131071000098303900) ec27162_10641_1_73 (ec27162_10641_1_218 B J) (ec27162_10641_1_340 B)

omit g in
@[reducible] noncomputable def ec27162_10641_1_533 :
    Nat :=
  ec27162_10641_1_476 ec27162_10641_1_60

omit g in
@[reducible] noncomputable def ec27162_10641_1_536 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 131071000104857500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 131071000104857500) ec27162_10641_1_55) :=
  fun (B J : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 131071000104857500) ec27162_10641_1_55 (ec27162_10641_1_218 B J) (ec27162_10641_1_330 B)

omit g in
@[reducible] noncomputable def ec27162_10641_1_538 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) ec27162_10641_1_5) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676) ec27162_10641_1_5 ec27162_10641_1_347 ec27162_10641_1_226

omit g in
@[reducible] noncomputable def ec27162_10641_1_539 :
    Nat :=
  ec27162_10641_1_481 ec27162_10641_1_60

omit g in
@[reducible] noncomputable def ec27162_10641_1_540 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec27162_10641_1_30) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) ec27162_10641_1_30 ec27162_10641_1_347 ec27162_10641_1_217

omit g in
@[reducible] noncomputable def ec27162_10641_1_547 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 8191749972638719)) ec27162_10641_1_518

omit g in
@[reducible] noncomputable def ec27162_10641_1_549 :
    Nat :=
  Nat.mul (nat_lit 100) ec27162_10641_1_533

omit g in
@[reducible] noncomputable def ec27162_10641_1_552 :
    Nat :=
  Nat.mul (nat_lit 2) ec27162_10641_1_539

omit g in
@[reducible] noncomputable def ec27162_10641_1_556 :
    Nat :=
  ec27162_10641_1_481 ec27162_10641_1_98

omit g in
@[reducible] noncomputable def ec27162_10641_1_560 :
    Nat :=
  ec27162_10641_1_476 ec27162_10641_1_98

omit g in
@[reducible] noncomputable def ec27162_10641_1_567 :
    Real → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3689348814741910328000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3689348814741910328000) ec27162_10641_1_16) :=
  fun (B J : Real) (L : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3689348814741910328000) ec27162_10641_1_16 (ec27162_10641_1_397 B J L) ec27162_10641_1_195

omit g in
@[reducible] noncomputable def ec27162_10641_1_568 :
    Nat :=
  ec27162_10641_1_476 ec27162_10641_1_155

omit g in
@[reducible] noncomputable def ec27162_10641_1_572 :
    Nat :=
  ec27162_10641_1_481 ec27162_10641_1_155

omit g in
@[reducible] noncomputable def ec27162_10641_1_581 :
    Nat :=
  ec27162_10641_1_481 ec27162_10641_1_219

omit g in
@[reducible] noncomputable def ec27162_10641_1_584 :
    Nat :=
  ec27162_10641_1_476 ec27162_10641_1_219

omit g in
@[reducible] noncomputable def ec27162_10641_1_602 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 80000000012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 80000000012) ec27162_10641_1_24) :=
  fun (K J : Real) ↦ ec27162_10641_1_69 (ec27162_10641_1_436 K J) ec27162_10641_1_202

omit g in
@[reducible] noncomputable def ec27162_10641_1_609 :
    Nat :=
  ec27162_10641_1_481 ec27162_10641_1_252

omit g in
@[reducible] noncomputable def ec27162_10641_1_611 :
    Nat :=
  ec27162_10641_1_476 ec27162_10641_1_252

omit g in
@[reducible] noncomputable def ec27162_10641_1_620 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3689348814741910326400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3689348814741910326400) ec27162_10641_1_15) :=
  fun (K J : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3689348814741910326400) ec27162_10641_1_15 (ec27162_10641_1_461 K J) ec27162_10641_1_212

omit g in
@[reducible] noncomputable def ec27162_10641_1_622 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 80000000012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 80000000012) ec27162_10641_1_75) :=
  fun (K : Real) ↦ ec27162_10641_1_95 (ec27162_10641_1_38 K) (ec27162_10641_1_521 K)

omit g in
@[reducible] noncomputable def ec27162_10641_1_631 :
    Nat :=
  ec27162_10641_1_476 ec27162_10641_1_294

omit g in
@[reducible] noncomputable def ec27162_10641_1_632 :
    Nat :=
  ec27162_10641_1_481 ec27162_10641_1_294

omit g in
@[reducible] noncomputable def ec27162_10641_1_633 :
    Nat :=
  ec27162_10641_1_481 ec27162_10641_1_304

omit g in
@[reducible] noncomputable def ec27162_10641_1_634 :
    Nat :=
  ec27162_10641_1_476 ec27162_10641_1_304

omit g in
@[reducible] noncomputable def ec27162_10641_1_636 :
    Nat :=
  ec27162_10641_1_481 ec27162_10641_1_327

omit g in
@[reducible] noncomputable def ec27162_10641_1_638 :
    Nat :=
  ec27162_10641_1_476 ec27162_10641_1_327

omit g in
@[reducible] noncomputable def ec27162_10641_1_640 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 800000002640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 800000002640) ec27162_10641_1_58) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 800000002640) ec27162_10641_1_58 ec27162_10641_1_347 ec27162_10641_1_377

omit g in
@[reducible] noncomputable def ec27162_10641_1_642 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec27162_10641_1_4) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) ec27162_10641_1_4 ec27162_10641_1_522 ec27162_10641_1_222

omit g in
@[reducible] noncomputable def ec27162_10641_1_643 :
    Nat :=
  ec27162_10641_1_481 ec27162_10641_1_353

omit g in
@[reducible] noncomputable def ec27162_10641_1_648 :
    Nat :=
  ec27162_10641_1_476 ec27162_10641_1_353

omit g in
@[reducible] noncomputable def ec27162_10641_1_650 :
    Nat :=
  ec27162_10641_1_476 ec27162_10641_1_361

omit g in
@[reducible] noncomputable def ec27162_10641_1_655 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32767000055705500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32767000055705500) ec27162_10641_1_60) :=
  fun (B J : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32767000055705500) ec27162_10641_1_60 ec27162_10641_1_347 (ec27162_10641_1_422 B J)

omit g in
@[reducible] noncomputable def ec27162_10641_1_658 :
    Nat :=
  ec27162_10641_1_481 ec27162_10641_1_361

omit g in
@[reducible] noncomputable def ec27162_10641_1_659 :
    Nat :=
  Nat.mul (nat_lit 2) ec27162_10641_1_648

omit g in
@[reducible] noncomputable def ec27162_10641_1_663 :
    Nat :=
  Nat.mul (nat_lit 65536) ec27162_10641_1_650

omit g in
@[reducible] noncomputable def ec27162_10641_1_664 :
    Nat :=
  ec27162_10641_1_476 ec27162_10641_1_403

omit g in
@[reducible] noncomputable def ec27162_10641_1_666 :
    Nat :=
  ec27162_10641_1_481 ec27162_10641_1_403

omit g in
@[reducible] noncomputable def ec27162_10641_1_672 :
    Nat :=
  ec27162_10641_1_476 ec27162_10641_1_426

omit g in
@[reducible] noncomputable def ec27162_10641_1_673 :
    Nat :=
  ec27162_10641_1_481 ec27162_10641_1_426

omit g in
@[reducible] noncomputable def ec27162_10641_1_677 :
    Nat :=
  ec27162_10641_1_481 ec27162_10641_1_448

omit g in
@[reducible] noncomputable def ec27162_10641_1_680 :
    Nat :=
  ec27162_10641_1_476 ec27162_10641_1_448

omit g in
@[reducible] noncomputable def ec27162_10641_1_700 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 131071000098303900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 131071000098303900) ec27162_10641_1_103) :=
  fun (B J : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 131071000098303900) ec27162_10641_1_103 ec27162_10641_1_347 (ec27162_10641_1_532 B J)

omit g in
@[reducible] noncomputable def ec27162_10641_1_703 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 131071000104857500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 131071000104857500) ec27162_10641_1_124) :=
  fun (B J : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 131071000104857500) ec27162_10641_1_124 ec27162_10641_1_347 (ec27162_10641_1_536 B J)

omit g in
@[reducible] noncomputable def ec27162_10641_1_711 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 80000000012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 80000000012) ec27162_10641_1_75) :=
  fun (K J : Real) ↦ ec27162_10641_1_95 (ec27162_10641_1_344 K) (ec27162_10641_1_602 K J)

omit g in
@[reducible] noncomputable def ec27162_10641_1_718 :
    Nat :=
  Nat.add ec27162_10641_1_549 ec27162_10641_1_517

omit g in
@[reducible] noncomputable def ec27162_10641_1_722 :
    Real → Real → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3689348814741910328000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3689348814741910328000) ec27162_10641_1_68) :=
  fun (B K J : Real) (L : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3689348814741910328000) ec27162_10641_1_68 (ec27162_10641_1_461 K J) (ec27162_10641_1_567 B J L)

omit g in
@[reducible] noncomputable def ec27162_10641_1_724 :
    Nat :=
  Nat.add ec27162_10641_1_507 ec27162_10641_1_572

omit g in
@[reducible] noncomputable def ec27162_10641_1_725 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3689348814741910326400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3689348814741910326400) ec27162_10641_1_62) :=
  fun (K J : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3689348814741910326400) ec27162_10641_1_62 (ec27162_10641_1_407 K J) (ec27162_10641_1_620 K J)

omit g in
@[reducible] noncomputable def ec27162_10641_1_726 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 16383)) ec27162_10641_1_718

omit g in
@[reducible] noncomputable def ec27162_10641_1_727 :
    Nat :=
  Nat.add ec27162_10641_1_556 ec27162_10641_1_552

omit g in
@[reducible] noncomputable def ec27162_10641_1_732 :
    Nat :=
  ec27162_10641_1_20 ec27162_10641_1_724

omit g in
@[reducible] noncomputable def ec27162_10641_1_736 :
    Nat :=
  Nat.add ec27162_10641_1_609 ec27162_10641_1_515

omit g in
@[reducible] noncomputable def ec27162_10641_1_740 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 80000000012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 80000000012) ec27162_10641_1_108) :=
  fun (K J : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 80000000012) ec27162_10641_1_108 (ec27162_10641_1_7 J) (ec27162_10641_1_711 K J)

omit g in
@[reducible] noncomputable def ec27162_10641_1_742 :
    Nat :=
  Nat.add ec27162_10641_1_631 ec27162_10641_1_505

omit g in
@[reducible] noncomputable def ec27162_10641_1_749 :
    Nat :=
  ec27162_10641_1_1 ec27162_10641_1_742

omit g in
@[reducible] noncomputable def ec27162_10641_1_752 :
    Nat :=
  Nat.add ec27162_10641_1_568 ec27162_10641_1_609

omit g in
@[reducible] noncomputable def ec27162_10641_1_755 :
    Real → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32767000055705500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32767000055705500) ec27162_10641_1_98) :=
  fun (B J : Real) (L : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32767000055705500) ec27162_10641_1_98 (ec27162_10641_1_385 B J L) (ec27162_10641_1_655 B J)

omit g in
@[reducible] noncomputable def ec27162_10641_1_757 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 800000002640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 800000002640) ec27162_10641_1_114) :=
  fun (K J : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 800000002640) ec27162_10641_1_114 (ec27162_10641_1_436 K J) ec27162_10641_1_640

omit g in
@[reducible] noncomputable def ec27162_10641_1_760 :
    Nat :=
  ec27162_10641_1_20 ec27162_10641_1_752

omit g in
@[reducible] noncomputable def ec27162_10641_1_763 :
    Nat :=
  Nat.add ec27162_10641_1_581 ec27162_10641_1_632

omit g in
@[reducible] noncomputable def ec27162_10641_1_770 :
    Real → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec27162_10641_1_26) :=
  fun (B J : Real) (L : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) ec27162_10641_1_26 (ec27162_10641_1_665 B J L) (ec27162_10641_1_483 B J)

omit g in
@[reducible] noncomputable def ec27162_10641_1_774 :
    Real → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) ec27162_10641_1_17) :=
  fun (B J : Real) (L : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) ec27162_10641_1_17 (ec27162_10641_1_665 B J L) (ec27162_10641_1_477 B J)

omit g in
@[reducible] noncomputable def ec27162_10641_1_778 :
    Nat :=
  Nat.add ec27162_10641_1_611 ec27162_10641_1_633

omit g in
@[reducible] noncomputable def ec27162_10641_1_780 :
    Nat :=
  Nat.add ec27162_10641_1_584 ec27162_10641_1_636

omit g in
@[reducible] noncomputable def ec27162_10641_1_787 :
    Nat :=
  ec27162_10641_1_1 ec27162_10641_1_778

omit g in
@[reducible] noncomputable def ec27162_10641_1_788 :
    Nat :=
  ec27162_10641_1_1 ec27162_10641_1_780

omit g in
@[reducible] noncomputable def ec27162_10641_1_804 :
    Nat :=
  Nat.add ec27162_10641_1_634 ec27162_10641_1_643

omit g in
@[reducible] noncomputable def ec27162_10641_1_808 :
    Nat :=
  ec27162_10641_1_1 ec27162_10641_1_804

omit g in
@[reducible] noncomputable def ec27162_10641_1_809 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3689348814741910326400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3689348814741910326400) ec27162_10641_1_117) :=
  fun (K J : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3689348814741910326400) ec27162_10641_1_117 ec27162_10641_1_347 (ec27162_10641_1_725 K J)

omit g in
@[reducible] noncomputable def ec27162_10641_1_811 :
    Nat :=
  Nat.add ec27162_10641_1_643 ec27162_10641_1_658

omit g in
@[reducible] noncomputable def ec27162_10641_1_813 :
    Real → Real → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3689348814741910328000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3689348814741910328000) ec27162_10641_1_123) :=
  fun (B K J : Real) (L : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3689348814741910328000) ec27162_10641_1_123 (ec27162_10641_1_407 K J) (ec27162_10641_1_722 B K J L)

omit g in
@[reducible] noncomputable def ec27162_10641_1_815 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 131071000104857500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 131071000104857500) ec27162_10641_1_166) :=
  fun (B J : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 131071000104857500) ec27162_10641_1_166 ec27162_10641_1_522 (ec27162_10641_1_703 B J)

omit g in
@[reducible] noncomputable def ec27162_10641_1_817 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 131071000098303900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 131071000098303900) ec27162_10641_1_157) :=
  fun (B J : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 131071000098303900) ec27162_10641_1_157 ec27162_10641_1_522 (ec27162_10641_1_700 B J)

omit g in
@[reducible] noncomputable def ec27162_10641_1_819 :
    Nat :=
  Nat.add ec27162_10641_1_659 ec27162_10641_1_673

omit g in
@[reducible] noncomputable def ec27162_10641_1_822 :
    Nat :=
  Nat.add ec27162_10641_1_547 ec27162_10641_1_726

omit g in
@[reducible] noncomputable def ec27162_10641_1_823 :
    Nat :=
  Nat.add ec27162_10641_1_658 ec27162_10641_1_677

omit g in
@[reducible] noncomputable def ec27162_10641_1_824 :
    Nat :=
  ec27162_10641_1_1 ec27162_10641_1_819

omit g in
@[reducible] noncomputable def ec27162_10641_1_830 :
    Nat :=
  Nat.add ec27162_10641_1_672 ec27162_10641_1_680

omit g in
@[reducible] noncomputable def ec27162_10641_1_837 :
    Real → Real → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec27162_10641_1_77) :=
  fun (B K J : Real) (L : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) ec27162_10641_1_77 (ec27162_10641_1_413 K J) (ec27162_10641_1_770 B J L)

omit g in
@[reducible] noncomputable def ec27162_10641_1_838 :
    Real → Real → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) ec27162_10641_1_74) :=
  fun (B K J : Real) (L : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) ec27162_10641_1_74 (ec27162_10641_1_413 K J) (ec27162_10641_1_774 B J L)

omit g in
@[reducible] noncomputable def ec27162_10641_1_839 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 131071000104857500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 131071000104857500) ec27162_10641_1_192) :=
  fun (B J : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 131071000104857500) ec27162_10641_1_192 B (ec27162_10641_1_815 B J)

omit g in
@[reducible] noncomputable def ec27162_10641_1_841 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 131071000098303900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 131071000098303900) ec27162_10641_1_224) :=
  fun (B J : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 131071000098303900) ec27162_10641_1_224 B (ec27162_10641_1_817 B J)

omit g in
@[reducible] noncomputable def ec27162_10641_1_842 :
    Nat :=
  Nat.add ec27162_10641_1_560 ec27162_10641_1_763

omit g in
@[reducible] noncomputable def ec27162_10641_1_843 :
    Nat :=
  ec27162_10641_1_1 ec27162_10641_1_842

omit g in
@[reducible] noncomputable def ec27162_10641_1_844 :
    Real → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32767000055705500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32767000055705500) ec27162_10641_1_155) :=
  fun (B J : Real) (L : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32767000055705500) ec27162_10641_1_155 ec27162_10641_1_522 (ec27162_10641_1_755 B J L)

omit g in
@[reducible] noncomputable def ec27162_10641_1_845 :
    Nat :=
  Nat.add ec27162_10641_1_664 ec27162_10641_1_727

omit g in
@[reducible] noncomputable def ec27162_10641_1_846 :
    Nat :=
  Nat.add ec27162_10641_1_663 ec27162_10641_1_736

omit g in
@[reducible] noncomputable def ec27162_10641_1_847 :
    Nat :=
  ec27162_10641_1_1 ec27162_10641_1_845

omit g in
@[reducible] noncomputable def ec27162_10641_1_848 :
    Nat :=
  ec27162_10641_1_27 ec27162_10641_1_846

omit g in
@[reducible] noncomputable def ec27162_10641_1_850 :
    Real → Real → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3689348814741910328000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3689348814741910328000) ec27162_10641_1_146) :=
  fun (B K J : Real) (L : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3689348814741910328000) ec27162_10641_1_146 (ec27162_10641_1_372 B J L) (ec27162_10641_1_813 B K J L)

omit g in
@[reducible] noncomputable def ec27162_10641_1_851 :
    Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3689348814741910326400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3689348814741910326400) ec27162_10641_1_170) :=
  fun (B K J : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3689348814741910326400) ec27162_10641_1_170 (ec27162_10641_1_460 B J) (ec27162_10641_1_809 K J)

omit g in
@[reducible] noncomputable def ec27162_10641_1_855 :
    Nat :=
  Nat.add ec27162_10641_1_509 ec27162_10641_1_823

omit g in
@[reducible] noncomputable def ec27162_10641_1_857 :
    Real → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32767000055705500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32767000055705500) ec27162_10641_1_219) :=
  fun (B J : Real) (L : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32767000055705500) ec27162_10641_1_219 (ec27162_10641_1_89 L) (ec27162_10641_1_844 B J L)

omit g in
@[reducible] noncomputable def ec27162_10641_1_859 :
    Nat :=
  ec27162_10641_1_1 ec27162_10641_1_855

omit g in
@[reducible] noncomputable def ec27162_10641_1_862 :
    Nat :=
  Nat.add ec27162_10641_1_638 ec27162_10641_1_811

omit g in
@[reducible] noncomputable def ec27162_10641_1_863 :
    Nat :=
  ec27162_10641_1_1 ec27162_10641_1_862

omit g in
@[reducible] noncomputable def ec27162_10641_1_866 :
    Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 131071000098303900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 131071000098303900) ec27162_10641_1_261) :=
  fun (B K J : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 131071000098303900) ec27162_10641_1_261 (ec27162_10641_1_436 K J) (ec27162_10641_1_841 B J)

omit g in
@[reducible] noncomputable def ec27162_10641_1_867 :
    Nat :=
  Nat.add ec27162_10641_1_760 ec27162_10641_1_732

omit g in
@[reducible] noncomputable def ec27162_10641_1_868 :
    Real → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32767000055705500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32767000055705500) ec27162_10641_1_252) :=
  fun (B J : Real) (L : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32767000055705500) ec27162_10641_1_252 B (ec27162_10641_1_857 B J L)

omit g in
@[reducible] noncomputable def ec27162_10641_1_869 :
    Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 131071000104857500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 131071000104857500) ec27162_10641_1_259) :=
  fun (B K J : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 131071000104857500) ec27162_10641_1_259 (ec27162_10641_1_436 K J) (ec27162_10641_1_839 B J)

omit g in
@[reducible] noncomputable def ec27162_10641_1_870 :
    Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3689348814741910326400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3689348814741910326400) ec27162_10641_1_231) :=
  fun (B K J : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3689348814741910326400) ec27162_10641_1_231 (ec27162_10641_1_234 B J) (ec27162_10641_1_851 B K J)

omit g in
@[reducible] noncomputable def ec27162_10641_1_871 :
    Nat :=
  Nat.add ec27162_10641_1_830 ec27162_10641_1_666

omit g in
@[reducible] noncomputable def ec27162_10641_1_872 :
    Real → Real → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3689348814741910328000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3689348814741910328000) ec27162_10641_1_194) :=
  fun (B K J : Real) (L : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3689348814741910328000) ec27162_10641_1_194 ec27162_10641_1_347 (ec27162_10641_1_850 B K J L)

omit g in
@[reducible] noncomputable def ec27162_10641_1_873 :
    Nat :=
  ec27162_10641_1_1 ec27162_10641_1_871

omit g in
@[reducible] noncomputable def ec27162_10641_1_877 :
    Nat :=
  Nat.add ec27162_10641_1_749 ec27162_10641_1_808

omit g in
@[reducible] noncomputable def ec27162_10641_1_878 :
    Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3689348814741910326400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3689348814741910326400) ec27162_10641_1_247) :=
  fun (B K J : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3689348814741910326400) ec27162_10641_1_247 (ec27162_10641_1_149 B J) (ec27162_10641_1_870 B K J)

omit g in
@[reducible] noncomputable def ec27162_10641_1_898 :
    Nat :=
  Nat.add ec27162_10641_1_788 ec27162_10641_1_822

omit g in
@[reducible] noncomputable def ec27162_10641_1_900 :
    Nat :=
  Nat.add ec27162_10641_1_787 ec27162_10641_1_824

omit g in
@[reducible] noncomputable def ec27162_10641_1_932 :
    Nat :=
  Nat.add ec27162_10641_1_843 ec27162_10641_1_847

omit g in
@[reducible] noncomputable def ec27162_10641_1_964 :
    Nat :=
  Nat.add ec27162_10641_1_863 ec27162_10641_1_848

omit g in
@[reducible] noncomputable def ec27162_10641_1_974 :
    Nat :=
  Nat.add ec27162_10641_1_859 ec27162_10641_1_873

omit g in
@[reducible] noncomputable def ec27162_10641_1_978 :
    Nat :=
  Nat.add ec27162_10641_1_867 ec27162_10641_1_900

omit g in
@[reducible] noncomputable def ec27162_10641_1_1000 :
    Nat :=
  Nat.add ec27162_10641_1_877 ec27162_10641_1_964

omit g in
@[reducible] noncomputable def ec27162_10641_1_1018 :
    Nat :=
  Nat.add ec27162_10641_1_898 ec27162_10641_1_978

omit g in
@[reducible] noncomputable def ec27162_10641_1_1020 :
    Nat :=
  Nat.add ec27162_10641_1_974 ec27162_10641_1_932

omit g in
@[reducible] noncomputable def ec27162_10641_1_1032 :
    Nat :=
  Nat.add ec27162_10641_1_1000 ec27162_10641_1_1020

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation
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
theorem ec27420_2864_1_491 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec27420_2864_1_56 ec27420_2864_1_433 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec27420_2864_1_56 ec27420_2864_1_433) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27420_2864_1_56 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 680) ec27420_2864_1_56 ec27420_2864_1_433

omit hy in
theorem ec27420_2864_1_514 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec27420_2864_1_41 ec27420_2864_1_461 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec27420_2864_1_41 ec27420_2864_1_461) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27420_2864_1_41 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4000004) ec27420_2864_1_41 ec27420_2864_1_461

omit hy in
theorem ec27420_2864_1_563 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4531024) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4531024) ec27420_2864_1_78 (ec27420_2864_1_520 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4531024) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4531024) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4531024) ec27420_2864_1_78 (ec27420_2864_1_520 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4531024) ec27420_2864_1_78 (ec27420_2864_1_520 P)

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end


