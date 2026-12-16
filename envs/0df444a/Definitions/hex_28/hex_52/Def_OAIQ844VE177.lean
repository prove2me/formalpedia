-- Prove2me | Definitions.hex_28.hex_52.Def_OAIQ844VE177
-- name    : OAIQ844VE177
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T18:03:31.351595+00:00
-- url     : https://prove2.me/theorems/28524d8b-c84c-5cb8-a22a-ac356248c9aa
-- title:
--   Definitions bundle OAIQ844VE177 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 61 declarations of OpenAI's Lean: 2 definitions and 59 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_3569_1_100`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_492`.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_GluingCorrection`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/GluingCorrection.lean), [`EffectiveVojta_Jacobian_ShortRows`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ShortRows.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE154`, `OAIQ844VE155` and `OAIQ844VE157` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE194`, `OAIQ844VE195`, `OAIQ844VE196` and `OAIQ844VE197`.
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
import Definitions.hex_cf.hex_27.Def_OAIQ844VE154
import Definitions.hex_4c.hex_c8.Def_OAIQ844VE155
import Definitions.hex_c5.hex_59.Def_OAIQ844VE157

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_GluingCorrection
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier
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

/-! ## Digit substitution -/

lemma eval_pull (x : a.Axis → ℤ) (f : R) :
    waeval (center p a.s x) (a.pull f) = waeval (center p a.s (a.decode x)) f := by
  simp only [pull, algHom_waeval, map_waeval_expandW_self, eval_input]

/-! ## Degree and energy bounds -/

variable (g : Scale B K H)
include g

section
variable {f : WP (Option a.ι) a.s (ZMod p)} (hf : Deg (wt p) (B * lastWeight p a.s) f)
include hf

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_100 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → Nat → Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_3569_1_23 B K H a)) → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ @ec73929_3569_1_42 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p

end

/-! ## Single correction -/

/-! ## Correcting -/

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

namespace Setup

include g

omit g in
theorem ec27162_4222_1_1557 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7922816249581759354560551321600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7922816249581759354560551321600) ec27162_4222_1_678 (ec27162_4222_1_1554 A D κ H c B S) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7922816249581759354560551321600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7922816249581759354560551321600) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7922816249581759354560551321600) ec27162_4222_1_678 (ec27162_4222_1_1554 A D κ H c B S)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_4222_1_678 d) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 7922816249581759354560551321600) ec27162_4222_1_678 (ec27162_4222_1_1554 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1558 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7922816249581759354560551321600) ec27162_4222_1_678 (ec27162_4222_1_1554 A D κ H c B S) ec27162_4222_1_678 (ec27162_4222_1_1554 A D κ H c B S) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 7922816249581759354560551321600) ec27162_4222_1_678 (ec27162_4222_1_1554 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1560 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7922816249581759354560551321600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7922816249581759354560551321600) ec27162_4222_1_678 (ec27162_4222_1_1554 A D κ H c B S) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7922816249581759354560551321600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7922816249581759354560551321600) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7922816249581759354560551321600) ec27162_4222_1_678 (ec27162_4222_1_1554 A D κ H c B S) d t :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 7922816249581759354560551321600) ec27162_4222_1_678 (ec27162_4222_1_1554 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1562 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7922816249581759354560551321600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7922816249581759354560551321600) ec27162_4222_1_678 (ec27162_4222_1_1554 A D κ H c B S) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7922816249581759354560551321600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7922816249581759354560551321600) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7922816249581759354560551321600) ec27162_4222_1_678 (ec27162_4222_1_1554 A D κ H c B S)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_4222_1_678 d) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 7922816249581759354560551321600) ec27162_4222_1_678 (ec27162_4222_1_1554 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1565 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1556 A D κ H c B S) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1556 A D κ H c B S) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1556 A D κ H c B S) (Nat.add k l) (Bool.or s t) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec27162_4222_1_1556 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1569 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1556 A D κ H c B S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1556 A D κ H c B S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec27162_4222_1_1556 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1570 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1556 A D κ H c B S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1556 A D κ H c B S) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1556 A D κ H c B S) (Nat.add k l) Bool.true :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec27162_4222_1_1556 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1571 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1556 A D κ H c B S) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1556 A D κ H c B S) (Nat.mul (Nat.succ n) k) s :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec27162_4222_1_1556 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1572 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1556 A D κ H c B S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1556 A D κ H c B S) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1556 A D κ H c B S) (Nat.add k l) Bool.false :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec27162_4222_1_1556 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1604 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7922816249581759354560551321600) ec27162_4222_1_678 (ec27162_4222_1_1554 A D κ H c B S) ec27162_4222_1_667 (ec27162_4222_1_1553 A D κ H c B S) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1560 A D κ H c B S ec27162_4222_1_667 (ec27162_4222_1_1126 A D κ H c S) (ec27162_4222_1_1553 A D κ H c B S) (ec27162_4222_1_1558 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1630 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7922816249581759354560551321600) ec27162_4222_1_678 (ec27162_4222_1_1554 A D κ H c B S) ec27162_4222_1_633 (ec27162_4222_1_1549 A D κ H c B S) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1560 A D κ H c B S ec27162_4222_1_633 (ec27162_4222_1_1120 A D κ H c S) (ec27162_4222_1_1549 A D κ H c B S) (ec27162_4222_1_1604 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1703 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7922816249581759354560551321600) ec27162_4222_1_678 (ec27162_4222_1_1554 A D κ H c B S) ec27162_4222_1_612 (ec27162_4222_1_1531 A D κ H c B S) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1560 A D κ H c B S ec27162_4222_1_612 (ec27162_4222_1_1306 A D κ H c S) (ec27162_4222_1_1531 A D κ H c B S) (ec27162_4222_1_1630 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1754 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7922816249581759354560551321600) ec27162_4222_1_678 (ec27162_4222_1_1554 A D κ H c B S) ec27162_4222_1_595 (ec27162_4222_1_1530 A D κ H c B S) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1560 A D κ H c B S ec27162_4222_1_595 (ec27162_4222_1_77 A) (ec27162_4222_1_1530 A D κ H c B S) (ec27162_4222_1_1703 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1812 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7922816249581759354560551321600) ec27162_4222_1_678 (ec27162_4222_1_1554 A D κ H c B S) ec27162_4222_1_548 (ec27162_4222_1_1520 A D κ H c B S) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1560 A D κ H c B S ec27162_4222_1_548 (ec27162_4222_1_1342 A D κ H c S) (ec27162_4222_1_1520 A D κ H c B S) (ec27162_4222_1_1754 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1856 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7922816249581759354560551321600) ec27162_4222_1_678 (ec27162_4222_1_1554 A D κ H c B S)) (ec27162_4222_1_11 A) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_4222_1_678 ec27162_4222_1_531) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1562 A D κ H c B S ec27162_4222_1_531 (ec27162_4222_1_11 A) (ec27162_4222_1_1518 A D κ H c B S) (ec27162_4222_1_1812 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1857 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7922816249581759354560551321600) ec27162_4222_1_678 (ec27162_4222_1_1554 A D κ H c B S)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec27162_4222_1_11 A)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_4222_1_678 ec27162_4222_1_531) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1557 A D κ H c B S ec27162_4222_1_531 (ec27162_4222_1_11 A) (ec27162_4222_1_1518 A D κ H c B S) (ec27162_4222_1_1812 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1858 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7922816249581759354560551321600) ec27162_4222_1_678 (ec27162_4222_1_1554 A D κ H c B S) ec27162_4222_1_531 (ec27162_4222_1_1518 A D κ H c B S) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1560 A D κ H c B S ec27162_4222_1_531 (ec27162_4222_1_11 A) (ec27162_4222_1_1518 A D κ H c B S) (ec27162_4222_1_1812 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1868 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1556 A D κ H c B S) (ec27162_4222_1_111 A) ec27162_4222_1_963 → @Eq.{1} Real (ec27162_4222_1_111 A) (ec27162_4222_1_11 A) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1556 A D κ H c B S) (Nat.add ec27162_4222_1_979 ec27162_4222_1_963) Bool.false :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1572 A D κ H c B S (ec27162_4222_1_11 A) (ec27162_4222_1_111 A) ec27162_4222_1_979 ec27162_4222_1_963 (ec27162_4222_1_1857 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1871 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7922816249581759354560551321600) ec27162_4222_1_678 (ec27162_4222_1_1554 A D κ H c B S) ec27162_4222_1_514 (ec27162_4222_1_1516 A D κ H c B S) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1560 A D κ H c B S ec27162_4222_1_514 (ec27162_4222_1_111 A) (ec27162_4222_1_1516 A D κ H c B S) (ec27162_4222_1_1858 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1872 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7922816249581759354560551321600) ec27162_4222_1_678 (ec27162_4222_1_1554 A D κ H c B S)) (ec27162_4222_1_111 A) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_4222_1_678 ec27162_4222_1_514) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1562 A D κ H c B S ec27162_4222_1_514 (ec27162_4222_1_111 A) (ec27162_4222_1_1516 A D κ H c B S) (ec27162_4222_1_1858 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1897 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7922816249581759354560551321600) ec27162_4222_1_678 (ec27162_4222_1_1554 A D κ H c B S)) (ec27162_4222_1_1363 A D κ H c S) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_4222_1_678 ec27162_4222_1_482) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1562 A D κ H c B S ec27162_4222_1_482 (ec27162_4222_1_1363 A D κ H c S) (ec27162_4222_1_1493 A D κ H c B S) (ec27162_4222_1_1871 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1898 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7922816249581759354560551321600) ec27162_4222_1_678 (ec27162_4222_1_1554 A D κ H c B S) ec27162_4222_1_482 (ec27162_4222_1_1493 A D κ H c B S) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1560 A D κ H c B S ec27162_4222_1_482 (ec27162_4222_1_1363 A D κ H c S) (ec27162_4222_1_1493 A D κ H c B S) (ec27162_4222_1_1871 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1925 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7922816249581759354560551321600) ec27162_4222_1_678 (ec27162_4222_1_1554 A D κ H c B S)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_4222_1_678 ec27162_4222_1_453) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1557 A D κ H c B S ec27162_4222_1_453 B (ec27162_4222_1_1491 A D κ H c B S) (ec27162_4222_1_1898 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1926 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7922816249581759354560551321600) ec27162_4222_1_678 (ec27162_4222_1_1554 A D κ H c B S) ec27162_4222_1_453 (ec27162_4222_1_1491 A D κ H c B S) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1560 A D κ H c B S ec27162_4222_1_453 B (ec27162_4222_1_1491 A D κ H c B S) (ec27162_4222_1_1898 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1927 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7922816249581759354560551321600) ec27162_4222_1_678 (ec27162_4222_1_1554 A D κ H c B S)) B (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_4222_1_678 ec27162_4222_1_453) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1562 A D κ H c B S ec27162_4222_1_453 B (ec27162_4222_1_1491 A D κ H c B S) (ec27162_4222_1_1898 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1940 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1556 A D κ H c B S) (ec27162_4222_1_1363 A D κ H c S) ec27162_4222_1_951 → @LT.lt.{0} Real Real.instLT B (ec27162_4222_1_1363 A D κ H c S) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1556 A D κ H c B S) (Nat.add ec27162_4222_1_920 ec27162_4222_1_951) Bool.true :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1570 A D κ H c B S B (ec27162_4222_1_1363 A D κ H c S) ec27162_4222_1_920 ec27162_4222_1_951 (ec27162_4222_1_1925 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1944 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7922816249581759354560551321600) ec27162_4222_1_678 (ec27162_4222_1_1554 A D κ H c B S) ec27162_4222_1_422 (ec27162_4222_1_1489 A D κ H c B S) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1560 A D κ H c B S ec27162_4222_1_422 (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.cut A) (ec27162_4222_1_1489 A D κ H c B S) (ec27162_4222_1_1926 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1958 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7922816249581759354560551321600) ec27162_4222_1_678 (ec27162_4222_1_1554 A D κ H c B S)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec27162_4222_1_1135 A D κ H c S)) (Nat.mul (nat_lit 8) ec27162_4222_1_1035) → ∀ (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 7922816249581759354560551321600) ec27162_4222_1_678 (Nat.add (Nat.add ec27162_4222_1_1522 ec27162_4222_1_1527) (Nat.mul (Nat.succ n) (Nat.add (Nat.mul (nat_lit 8) ec27162_4222_1_1035) ec27162_4222_1_929)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7922816249581759354560551321600) ec27162_4222_1_678 (ec27162_4222_1_1554 A D κ H c B S)) (Nat.add ec27162_4222_1_1522 ec27162_4222_1_1527) s → @LE.le.{0} Real Real.instLE B (ec27162_4222_1_1135 A D κ H c S) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 7922816249581759354560551321600) ec27162_4222_1_678 (ec27162_4222_1_1554 A D κ H c B S) (Nat.add ec27162_4222_1_1522 ec27162_4222_1_1527) B (ec27162_4222_1_1135 A D κ H c S) ec27162_4222_1_929 (Nat.mul (nat_lit 8) ec27162_4222_1_1035) (ec27162_4222_1_1927 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1963 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7922816249581759354560551321600) ec27162_4222_1_678 (ec27162_4222_1_1554 A D κ H c B S) ec27162_4222_1_412 (ec27162_4222_1_1470 A D κ H c B S) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1560 A D κ H c B S ec27162_4222_1_412 (ec27162_4222_1_809 A D κ H c S) (ec27162_4222_1_1470 A D κ H c B S) (ec27162_4222_1_1944 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1965 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7922816249581759354560551321600) ec27162_4222_1_678 (ec27162_4222_1_1554 A D κ H c B S)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec27162_4222_1_809 A D κ H c S)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_4222_1_678 ec27162_4222_1_412) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1557 A D κ H c B S ec27162_4222_1_412 (ec27162_4222_1_809 A D κ H c S) (ec27162_4222_1_1470 A D κ H c B S) (ec27162_4222_1_1944 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1980 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1556 A D κ H c B S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec27162_4222_1_809 A D κ H c S))) (Nat.mul (nat_lit 4) ec27162_4222_1_883) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1569 A D κ H c B S (ec27162_4222_1_809 A D κ H c S) ec27162_4222_1_883 (nat_lit 4) (ec27162_4222_1_1965 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1985 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7922816249581759354560551321600) ec27162_4222_1_678 (ec27162_4222_1_1554 A D κ H c B S) ec27162_4222_1_374 (ec27162_4222_1_1466 A D κ H c B S) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1560 A D κ H c B S ec27162_4222_1_374 A (ec27162_4222_1_1466 A D κ H c B S) (ec27162_4222_1_1963 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1997 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1556 A D κ H c B S) B ec27162_4222_1_929 → @LT.lt.{0} Real Real.instLT (ec27162_4222_1_835 A D κ H c S) B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1556 A D κ H c B S) (Nat.add ec27162_4222_1_904 ec27162_4222_1_929) Bool.true :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1570 A D κ H c B S (ec27162_4222_1_835 A D κ H c S) B ec27162_4222_1_904 ec27162_4222_1_929 (ec27162_4222_1_1980 A D κ H c B S)

omit g in
theorem ec27162_4222_1_2006 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7922816249581759354560551321600) ec27162_4222_1_678 (ec27162_4222_1_1554 A D κ H c B S) ec27162_4222_1_273 (ec27162_4222_1_1464 A D κ H c B S) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1560 A D κ H c B S ec27162_4222_1_273 (ec27162_4222_1_443 A D κ H c S) (ec27162_4222_1_1464 A D κ H c B S) (ec27162_4222_1_1985 A D κ H c B S)

omit g in
theorem ec27162_4222_1_2013 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 7922816249581759354560551321600) ec27162_4222_1_678 (Nat.add (Nat.add ec27162_4222_1_1522 ec27162_4222_1_1527) (Nat.mul (Nat.succ n) (Nat.add (Nat.mul (nat_lit 8) ec27162_4222_1_1035) ec27162_4222_1_929)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7922816249581759354560551321600) ec27162_4222_1_678 (ec27162_4222_1_1554 A D κ H c B S)) (Nat.add ec27162_4222_1_1522 ec27162_4222_1_1527) s → @LE.le.{0} Real Real.instLE B (ec27162_4222_1_1135 A D κ H c S) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1958 A D κ H c B S (ec27162_4222_1_1569 A D κ H c B S (ec27162_4222_1_1126 A D κ H c S) ec27162_4222_1_1035 (nat_lit 8) (ec27162_4222_1_1557 A D κ H c B S ec27162_4222_1_667 (ec27162_4222_1_1126 A D κ H c S) (ec27162_4222_1_1553 A D κ H c B S) (ec27162_4222_1_1558 A D κ H c B S)))

omit g in
theorem ec27162_4222_1_2014 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 7922816249581759354560551321600) ec27162_4222_1_678 (Nat.add (Nat.add ec27162_4222_1_1522 ec27162_4222_1_1527) (Nat.mul (Nat.succ (nat_lit 819199)) (Nat.add (Nat.mul (nat_lit 8) ec27162_4222_1_1035) ec27162_4222_1_929)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7922816249581759354560551321600) ec27162_4222_1_678 (ec27162_4222_1_1554 A D κ H c B S)) (Nat.add ec27162_4222_1_1522 ec27162_4222_1_1527) s → @LE.le.{0} Real Real.instLE B (ec27162_4222_1_1135 A D κ H c S) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_2013 A D κ H c B S (nat_lit 819199)

omit g in
theorem ec27162_4222_1_2015 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7922816249581759354560551321600) ec27162_4222_1_678 (ec27162_4222_1_1554 A D κ H c B S)) (Nat.add ec27162_4222_1_1522 ec27162_4222_1_1527) s → @LE.le.{0} Real Real.instLE B (ec27162_4222_1_1135 A D κ H c S) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_2014 A D κ H c B S (@Eq.refl.{1} Bool Bool.true)

omit g in
theorem ec27162_4222_1_2016 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7922816249581759354560551321600) ec27162_4222_1_678 (ec27162_4222_1_1554 A D κ H c B S)) (Nat.add ec27162_4222_1_1522 ec27162_4222_1_1527) Bool.true → @LE.le.{0} Real Real.instLE B (ec27162_4222_1_1135 A D κ H c S) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_2015 A D κ H c B S Bool.true

omit g in
theorem ec27162_4222_1_2021 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7922816249581759354560551321600) ec27162_4222_1_678 (ec27162_4222_1_1554 A D κ H c B S) ec27162_4222_1_209 (ec27162_4222_1_1392 A D κ H c B S) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1560 A D κ H c B S ec27162_4222_1_209 (ec27162_4222_1_1344 A D κ H c S) (ec27162_4222_1_1392 A D κ H c B S) (ec27162_4222_1_2006 A D κ H c B S)

omit g in
theorem ec27162_4222_1_2027 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7922816249581759354560551321600) ec27162_4222_1_678 (ec27162_4222_1_1554 A D κ H c B S) ec27162_4222_1_132 (ec27162_4222_1_1382 A D κ H c B S) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1560 A D κ H c B S ec27162_4222_1_132 ec27162_4222_1_475 (ec27162_4222_1_1382 A D κ H c B S) (ec27162_4222_1_2021 A D κ H c B S)

omit g in
theorem ec27162_4222_1_2034 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7922816249581759354560551321600) ec27162_4222_1_678 (ec27162_4222_1_1554 A D κ H c B S)) (ec27162_4222_1_1364 A D κ H c S) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_4222_1_678 ec27162_4222_1_69) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1562 A D κ H c B S ec27162_4222_1_69 (ec27162_4222_1_1364 A D κ H c S) (ec27162_4222_1_464 B) (ec27162_4222_1_2027 A D κ H c B S)

omit g in
theorem ec27162_4222_1_2035 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7922816249581759354560551321600) ec27162_4222_1_678 (ec27162_4222_1_1554 A D κ H c B S) ec27162_4222_1_69 (ec27162_4222_1_464 B) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1560 A D κ H c B S ec27162_4222_1_69 (ec27162_4222_1_1364 A D κ H c S) (ec27162_4222_1_464 B) (ec27162_4222_1_2027 A D κ H c B S)

omit g in
theorem ec27162_4222_1_2039 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @Eq.{1} Real (ec27162_4222_1_111 A) (ec27162_4222_1_11 A) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1556 A D κ H c B S) (Nat.add ec27162_4222_1_979 ec27162_4222_1_963) Bool.false :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1868 A D κ H c B S (ec27162_4222_1_1872 A D κ H c B S)

omit g in
theorem ec27162_4222_1_2040 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1556 A D κ H c B S) (Nat.add ec27162_4222_1_979 ec27162_4222_1_963) Bool.false :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_2039 A D κ H c B S (ec27162_4222_1_62 A)

omit g in
theorem ec27162_4222_1_2042 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7922816249581759354560551321600) ec27162_4222_1_678 (ec27162_4222_1_1554 A D κ H c B S)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec27162_4222_1_30 B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_4222_1_678 ec27162_4222_1_18) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1557 A D κ H c B S ec27162_4222_1_18 (ec27162_4222_1_30 B) ec27162_4222_1_295 (ec27162_4222_1_2035 A D κ H c B S)

omit g in
theorem ec27162_4222_1_2044 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7922816249581759354560551321600) ec27162_4222_1_678 (ec27162_4222_1_1554 A D κ H c B S) ec27162_4222_1_18 ec27162_4222_1_295 :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1560 A D κ H c B S ec27162_4222_1_18 (ec27162_4222_1_30 B) ec27162_4222_1_295 (ec27162_4222_1_2035 A D κ H c B S)

omit g in
theorem ec27162_4222_1_2053 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1556 A D κ H c B S) (Nat.mul (Nat.succ (nat_lit 107374182399)) ec27162_4222_1_1221) Bool.false :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1571 A D κ H c B S ec27162_4222_1_1221 Bool.false (nat_lit 107374182399) (ec27162_4222_1_2040 A D κ H c B S)

omit g in
theorem ec27162_4222_1_2054 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7922816249581759354560551321600) ec27162_4222_1_678 (ec27162_4222_1_1554 A D κ H c B S)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec27162_4222_1_102) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_4222_1_678 (nat_lit 1)) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1557 A D κ H c B S (nat_lit 1) ec27162_4222_1_102 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7922816249581759354560551321600)) (ec27162_4222_1_2044 A D κ H c B S)

omit g in
theorem ec27162_4222_1_2057 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1556 A D κ H c B S) (ec27162_4222_1_1364 A D κ H c S) ec27162_4222_1_779 → @LT.lt.{0} Real Real.instLT (ec27162_4222_1_30 B) (ec27162_4222_1_1364 A D κ H c S) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1556 A D κ H c B S) (Nat.add ec27162_4222_1_754 ec27162_4222_1_779) Bool.true :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1570 A D κ H c B S (ec27162_4222_1_30 B) (ec27162_4222_1_1364 A D κ H c S) ec27162_4222_1_754 ec27162_4222_1_779 (ec27162_4222_1_2042 A D κ H c B S)

omit g in
theorem ec27162_4222_1_2061 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1556 A D κ H c B S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec27162_4222_1_102)) (Nat.mul (nat_lit 18446744073709551616) ec27162_4222_1_710) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1569 A D κ H c B S ec27162_4222_1_102 ec27162_4222_1_710 (nat_lit 18446744073709551616) (ec27162_4222_1_2054 A D κ H c B S)

omit g in
theorem ec27162_4222_1_2070 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1556 A D κ H c B S) (ec27162_4222_1_11 A) ec27162_4222_1_972 → @LT.lt.{0} Real Real.instLT ec27162_4222_1_179 (ec27162_4222_1_11 A) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1556 A D κ H c B S) (Nat.add ec27162_4222_1_745 ec27162_4222_1_972) Bool.true :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1570 A D κ H c B S ec27162_4222_1_179 (ec27162_4222_1_11 A) ec27162_4222_1_745 ec27162_4222_1_972 (ec27162_4222_1_2061 A D κ H c B S)

omit g in
theorem ec27162_4222_1_2085 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @LT.lt.{0} Real Real.instLT B (ec27162_4222_1_1363 A D κ H c S) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1556 A D κ H c B S) (Nat.add ec27162_4222_1_920 ec27162_4222_1_951) Bool.true :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1940 A D κ H c B S (ec27162_4222_1_1897 A D κ H c B S)

omit g in
theorem ec27162_4222_1_2099 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @LT.lt.{0} Real Real.instLT (ec27162_4222_1_835 A D κ H c S) B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1556 A D κ H c B S) (Nat.add ec27162_4222_1_904 ec27162_4222_1_929) Bool.true :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1997 A D κ H c B S (ec27162_4222_1_1927 A D κ H c B S)

omit g in
theorem ec27162_4222_1_2124 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @LT.lt.{0} Real Real.instLT ec27162_4222_1_179 (ec27162_4222_1_11 A) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1556 A D κ H c B S) (Nat.add ec27162_4222_1_745 ec27162_4222_1_972) Bool.true :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_2070 A D κ H c B S (ec27162_4222_1_1856 A D κ H c B S)

omit g in
theorem ec27162_4222_1_2134 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1556 A D κ H c B S) (Nat.add ec27162_4222_1_745 ec27162_4222_1_972) Bool.true :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_4222_1_2124 A D κ H c B S (ec27162_4222_1_1615 A D κ H c B K g)

omit g in
theorem ec27162_4222_1_2137 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1556 A D κ H c B S) (Nat.mul (Nat.succ (nat_lit 107374182374)) ec27162_4222_1_1153) Bool.true :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_4222_1_1571 A D κ H c B S ec27162_4222_1_1153 Bool.true (nat_lit 107374182374) (ec27162_4222_1_2134 A D κ H c B K S g)

omit g in
theorem ec27162_4222_1_2139 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1556 A D κ H c B S) ec27162_4222_1_1356 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1556 A D κ H c B S) (Nat.add ec27162_4222_1_1164 ec27162_4222_1_1356) (Bool.or Bool.true Bool.true) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_4222_1_1565 A D κ H c B S ec27162_4222_1_1164 ec27162_4222_1_1356 Bool.true Bool.true (ec27162_4222_1_2137 A D κ H c B K S g)

omit g in
theorem ec27162_4222_1_2147 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @LT.lt.{0} Real Real.instLT (ec27162_4222_1_30 B) (ec27162_4222_1_1364 A D κ H c S) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1556 A D κ H c B S) (Nat.add ec27162_4222_1_754 ec27162_4222_1_779) Bool.true :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_2057 A D κ H c B S (ec27162_4222_1_2034 A D κ H c B S)

end Setup

include g

/-! ## Target -/

omit g in
@[reducible] noncomputable def ec27162_7006_1_492 :
    Nat :=
  ec27162_7006_1_292 ec27162_7006_1_50

/-! ## Lift -/

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation
end
end


