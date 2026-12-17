-- Prove2me | Definitions.hex_70.hex_ce.Def_OAIQ844VE440
-- name    : OAIQ844VE440
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-17T00:01:40.769885+00:00
-- url     : https://prove2.me/theorems/70ce8567-b562-5f36-bc61-c42ed9c7cb45
-- title:
--   Definitions bundle OAIQ844VE440 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 76 declarations of OpenAI's Lean: 13 definitions and 63 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_106`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_152`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_168`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_216`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_220`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_276`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_342`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_394`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_52`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_84`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_93`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_534`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_672`.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_GluingCorrection`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/GluingCorrection.lean), [`EffectiveVojta_Jacobian_ShortRows`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ShortRows.lean), [`EffectiveVojta_Obstruction_PaddedPath`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/PaddedPath.lean), [`EffectiveVojta_Obstruction_Padding`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/Padding.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE434`, `OAIQ844VE435`, `OAIQ844VE436` and `OAIQ844VE437` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE446`, `OAIQ844VE447`, `OAIQ844VE448` and `OAIQ844VE449`.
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
import Definitions.hex_6c.hex_ce.Def_OAIQ844VE437

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_GluingCorrection
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instModuleR _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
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
theorem ec73929_6895_1_1724 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)), @NonUnitalAlgHomClass.{0, 0, 0, 0} (@AlgHom.{0, 0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (ec73929_6895_1_59 p ec_h0) (ec73929_6895_1_155 B K H a p ec_h0) (ec73929_6895_1_151 B K H a p ec_h0) (ec73929_6895_1_181 B K H a p ec_h0) (ec73929_6895_1_178 B K H a p ec_h0)) (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@Semiring.toMonoid.{0} (ZMod p) (@CommSemiring.toSemiring.{0} (ZMod p) (ec73929_6895_1_59 p ec_h0))) (@NonAssocSemiring.toNonUnitalNonAssocSemiring.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@Semiring.toNonAssocSemiring.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (ec73929_6895_1_155 B K H a p ec_h0))) (@NonAssocSemiring.toNonUnitalNonAssocSemiring.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@Semiring.toNonAssocSemiring.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (ec73929_6895_1_151 B K H a p ec_h0))) (@Module.toDistribMulAction.{0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@CommSemiring.toSemiring.{0} (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@Semiring.toAddCommMonoid.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (ec73929_6895_1_155 B K H a p ec_h0)) (@Algebra.toModule.{0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (ec73929_6895_1_59 p ec_h0) (ec73929_6895_1_155 B K H a p ec_h0) (ec73929_6895_1_181 B K H a p ec_h0))) (@Module.toDistribMulAction.{0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@CommSemiring.toSemiring.{0} (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@Semiring.toAddCommMonoid.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (ec73929_6895_1_151 B K H a p ec_h0)) (@Algebra.toModule.{0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (ec73929_6895_1_59 p ec_h0) (ec73929_6895_1_151 B K H a p ec_h0) (ec73929_6895_1_178 B K H a p ec_h0))) (ec73929_6895_1_210 B K H a p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1588 B K H a p ec_h0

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
theorem ec27162_8072_1_6066 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 33924) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 33924) ec27162_8072_1_536 (ec27162_8072_1_2174 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 33924) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 33924) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 33924) ec27162_8072_1_536 (ec27162_8072_1_2174 H K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_536 d) :=
  fun (H K : Real) ↦ ec27162_8072_1_5715 H K

omit g in
theorem ec27162_8072_1_6102 :
    ∀ (H B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1962504) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1962504) ec27162_8072_1_471 (ec27162_8072_1_1755 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1962504) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1962504) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1962504) ec27162_8072_1_471 (ec27162_8072_1_1755 H B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_471 d) :=
  fun (H B : Real) ↦ ec27162_8072_1_5759 H B

omit g in
theorem ec27162_8072_1_6106 :
    ∀ (H B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1962504) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1962504) ec27162_8072_1_471 (ec27162_8072_1_1755 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1962504) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1962504) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1962504) ec27162_8072_1_471 (ec27162_8072_1_1755 H B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_471 d) :=
  fun (H B : Real) ↦ ec27162_8072_1_5748 H B

omit g in
theorem ec27162_8072_1_6237 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 33924) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 33924) ec27162_8072_1_536 (ec27162_8072_1_2174 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 33924) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 33924) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 33924) ec27162_8072_1_536 (ec27162_8072_1_2174 H K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_536 d) :=
  fun (H K : Real) ↦ ec27162_8072_1_6066 H K

omit g in
theorem ec27162_8072_1_6293 :
    ∀ (H B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1962504) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1962504) ec27162_8072_1_471 (ec27162_8072_1_1755 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1962504) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1962504) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1962504) ec27162_8072_1_471 (ec27162_8072_1_1755 H B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_471 d) :=
  fun (H B : Real) ↦ ec27162_8072_1_6102 H B

omit g in
theorem ec27162_8072_1_6304 :
    ∀ (H B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1962504) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1962504) ec27162_8072_1_471 (ec27162_8072_1_1755 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1962504) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1962504) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1962504) ec27162_8072_1_471 (ec27162_8072_1_1755 H B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_471 d) :=
  fun (H B : Real) ↦ ec27162_8072_1_6106 H B

omit g in
theorem ec27162_8072_1_6393 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 33924) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 33924) ec27162_8072_1_536 (ec27162_8072_1_2174 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 33924) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 33924) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 33924) ec27162_8072_1_536 (ec27162_8072_1_2174 H K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_536 d) :=
  fun (H K : Real) ↦ ec27162_8072_1_6237 H K

omit g in
theorem ec27162_8072_1_6436 :
    ∀ (H B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1962504) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1962504) ec27162_8072_1_471 (ec27162_8072_1_1755 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1962504) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1962504) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1962504) ec27162_8072_1_471 (ec27162_8072_1_1755 H B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_471 d) :=
  fun (H B : Real) ↦ ec27162_8072_1_6293 H B

omit g in
theorem ec27162_8072_1_6439 :
    ∀ (H B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1962504) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1962504) ec27162_8072_1_471 (ec27162_8072_1_1755 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1962504) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1962504) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1962504) ec27162_8072_1_471 (ec27162_8072_1_1755 H B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_471 d) :=
  fun (H B : Real) ↦ ec27162_8072_1_6304 H B

omit g in
theorem ec27162_8072_1_6482 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3084) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3084) ec27162_8072_1_548 (ec27162_8072_1_1847 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3084) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3084) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3084) ec27162_8072_1_548 (ec27162_8072_1_1847 H K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_548 d) :=
  fun (H K : Real) ↦ ec27162_8072_1_6210 H K

omit g in
theorem ec27162_8072_1_6619 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3084) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3084) ec27162_8072_1_548 (ec27162_8072_1_1847 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3084) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3084) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3084) ec27162_8072_1_548 (ec27162_8072_1_1847 H K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_548 d) :=
  fun (H K : Real) ↦ ec27162_8072_1_6482 H K

omit g in
theorem ec27162_8072_1_6652 :
    ∀ (H B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1962504) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1962504) ec27162_8072_1_471 (ec27162_8072_1_1755 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1962504) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1962504) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1962504) ec27162_8072_1_471 (ec27162_8072_1_1755 H B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_471 d) :=
  fun (H B : Real) ↦ ec27162_8072_1_6436 H B

omit g in
theorem ec27162_8072_1_6656 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45035996273705080) ec27162_8072_1_501 (ec27162_8072_1_2305 H K) ec27162_8072_1_206 (ec27162_8072_1_1889 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_6532 H K

omit g in
theorem ec27162_8072_1_6667 :
    ∀ (H B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1962504) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1962504) ec27162_8072_1_471 (ec27162_8072_1_1755 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1962504) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1962504) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1962504) ec27162_8072_1_471 (ec27162_8072_1_1755 H B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_471 d) :=
  fun (H B : Real) ↦ ec27162_8072_1_6439 H B

omit g in
theorem ec27162_8072_1_6694 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 33924) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 33924) ec27162_8072_1_536 (ec27162_8072_1_2174 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 33924) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 33924) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 33924) ec27162_8072_1_536 (ec27162_8072_1_2174 H K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_536 d) :=
  fun (H K : Real) ↦ ec27162_8072_1_6393 H K

omit g in
theorem ec27162_8072_1_6787 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3084) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3084) ec27162_8072_1_548 (ec27162_8072_1_1847 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3084) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3084) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3084) ec27162_8072_1_548 (ec27162_8072_1_1847 H K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_548 d) :=
  fun (H K : Real) ↦ ec27162_8072_1_6619 H K

omit g in
theorem ec27162_8072_1_6826 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 33924) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 33924) ec27162_8072_1_536 (ec27162_8072_1_2174 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 33924) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 33924) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 33924) ec27162_8072_1_536 (ec27162_8072_1_2174 H K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_536 d) :=
  fun (H K : Real) ↦ ec27162_8072_1_6694 H K

omit g in
theorem ec27162_8072_1_6837 :
    ∀ (H B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1962504) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1962504) ec27162_8072_1_471 (ec27162_8072_1_1755 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1962504) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1962504) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1962504) ec27162_8072_1_471 (ec27162_8072_1_1755 H B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_471 d) :=
  fun (H B : Real) ↦ ec27162_8072_1_6652 H B

omit g in
theorem ec27162_8072_1_6865 :
    ∀ (H B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1962504) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1962504) ec27162_8072_1_471 (ec27162_8072_1_1755 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1962504) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1962504) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1962504) ec27162_8072_1_471 (ec27162_8072_1_1755 H B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_471 d) :=
  fun (H B : Real) ↦ ec27162_8072_1_6667 H B

omit g in
theorem ec27162_8072_1_6892 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45035996273705080) ec27162_8072_1_501 (ec27162_8072_1_2305 H K) ec27162_8072_1_206 (ec27162_8072_1_1889 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_6656 H K

omit g in
theorem ec27162_8072_1_6990 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 33924) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 33924) ec27162_8072_1_536 (ec27162_8072_1_2174 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 33924) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 33924) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 33924) ec27162_8072_1_536 (ec27162_8072_1_2174 H K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_536 d) :=
  fun (H K : Real) ↦ ec27162_8072_1_6826 H K

omit g in
theorem ec27162_8072_1_7015 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18114680) ec27162_8072_1_466 (ec27162_8072_1_2307 H K) ec27162_8072_1_185 (ec27162_8072_1_1899 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_6884 H K

omit g in
theorem ec27162_8072_1_7031 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 45035996273705080) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45035996273705080) ec27162_8072_1_501 (ec27162_8072_1_2305 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45035996273705080) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 45035996273705080) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45035996273705080) ec27162_8072_1_501 (ec27162_8072_1_2305 H K)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_501 d) :=
  fun (H K : Real) ↦ ec27162_8072_1_6775 H K

omit g in
theorem ec27162_8072_1_7039 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45035996273705080) ec27162_8072_1_501 (ec27162_8072_1_2305 H K) ec27162_8072_1_206 (ec27162_8072_1_1889 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_6892 H K

omit g in
theorem ec27162_8072_1_7055 :
    ∀ (H B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22356520) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22356520) ec27162_8072_1_452 (ec27162_8072_1_2115 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22356520) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22356520) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22356520) ec27162_8072_1_452 (ec27162_8072_1_2115 H B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_452 d) :=
  fun (H B : Real) ↦ ec27162_8072_1_6839 H B

omit g in
theorem ec27162_8072_1_7063 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14724) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14724) ec27162_8072_1_485 (ec27162_8072_1_1852 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14724) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14724) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14724) ec27162_8072_1_485 (ec27162_8072_1_1852 H K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_485 d) :=
  fun (H K : Real) ↦ ec27162_8072_1_6863 H K

omit g in
theorem ec27162_8072_1_7072 :
    ∀ (H B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1962504) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1962504) ec27162_8072_1_471 (ec27162_8072_1_1755 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1962504) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1962504) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1962504) ec27162_8072_1_471 (ec27162_8072_1_1755 H B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_471 d) :=
  fun (H B : Real) ↦ ec27162_8072_1_6837 H B

omit g in
theorem ec27162_8072_1_7089 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3084) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3084) ec27162_8072_1_548 (ec27162_8072_1_1847 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3084) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3084) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3084) ec27162_8072_1_548 (ec27162_8072_1_1847 H K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_548 d) :=
  fun (H K : Real) ↦ ec27162_8072_1_6787 H K

omit g in
theorem ec27162_8072_1_7090 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14724) ec27162_8072_1_485 (ec27162_8072_1_1852 H K) ec27162_8072_1_84 ec27162_8072_1_724 :=
  fun (H K : Real) ↦ ec27162_8072_1_6857 H K

omit g in
theorem ec27162_8072_1_7110 :
    ∀ (H B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1962504) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1962504) ec27162_8072_1_471 (ec27162_8072_1_1755 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1962504) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1962504) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1962504) ec27162_8072_1_471 (ec27162_8072_1_1755 H B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_471 d) :=
  fun (H B : Real) ↦ ec27162_8072_1_6865 H B

omit g in
theorem ec27162_8072_1_7173 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 45035996273705080) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45035996273705080) ec27162_8072_1_501 (ec27162_8072_1_2305 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45035996273705080) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 45035996273705080) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45035996273705080) ec27162_8072_1_501 (ec27162_8072_1_2305 H K)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_501 d) :=
  fun (H K : Real) ↦ ec27162_8072_1_7031 H K

omit g in
theorem ec27162_8072_1_7176 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45035996273705080) ec27162_8072_1_501 (ec27162_8072_1_2305 H K) ec27162_8072_1_206 (ec27162_8072_1_1889 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_7039 H K

omit g in
theorem ec27162_8072_1_7179 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 33924) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 33924) ec27162_8072_1_536 (ec27162_8072_1_2174 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 33924) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 33924) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 33924) ec27162_8072_1_536 (ec27162_8072_1_2174 H K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_536 d) :=
  fun (H K : Real) ↦ ec27162_8072_1_6990 H K

omit g in
theorem ec27162_8072_1_7183 :
    ∀ (H B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1962504) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1962504) ec27162_8072_1_471 (ec27162_8072_1_1755 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1962504) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1962504) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1962504) ec27162_8072_1_471 (ec27162_8072_1_1755 H B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_471 d) :=
  fun (H B : Real) ↦ ec27162_8072_1_7072 H B

omit g in
theorem ec27162_8072_1_7228 :
    ∀ (H B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1962504) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1962504) ec27162_8072_1_471 (ec27162_8072_1_1755 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1962504) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1962504) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1962504) ec27162_8072_1_471 (ec27162_8072_1_1755 H B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_471 d) :=
  fun (H B : Real) ↦ ec27162_8072_1_7110 H B

omit g in
theorem ec27162_8072_1_7236 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14724) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14724) ec27162_8072_1_485 (ec27162_8072_1_1852 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14724) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14724) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14724) ec27162_8072_1_485 (ec27162_8072_1_1852 H K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_485 d) :=
  fun (H K : Real) ↦ ec27162_8072_1_7063 H K

omit g in
theorem ec27162_8072_1_7259 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14724) ec27162_8072_1_485 (ec27162_8072_1_1852 H K) ec27162_8072_1_84 ec27162_8072_1_724 :=
  fun (H K : Real) ↦ ec27162_8072_1_7090 H K

omit g in
theorem ec27162_8072_1_7271 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3084) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3084) ec27162_8072_1_548 (ec27162_8072_1_1847 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3084) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3084) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3084) ec27162_8072_1_548 (ec27162_8072_1_1847 H K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_548 d) :=
  fun (H K : Real) ↦ ec27162_8072_1_7089 H K

omit g in
theorem ec27162_8072_1_7283 :
    ∀ (H B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22356520) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22356520) ec27162_8072_1_452 (ec27162_8072_1_2115 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22356520) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22356520) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22356520) ec27162_8072_1_452 (ec27162_8072_1_2115 H B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_452 d) :=
  fun (H B : Real) ↦ ec27162_8072_1_7055 H B

omit g in
theorem ec27162_8072_1_7343 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 33924) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 33924) ec27162_8072_1_536 (ec27162_8072_1_2174 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 33924) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 33924) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 33924) ec27162_8072_1_536 (ec27162_8072_1_2174 H K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_536 d) :=
  fun (H K : Real) ↦ ec27162_8072_1_7179 H K

omit g in
theorem ec27162_8072_1_7361 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14724) ec27162_8072_1_485 (ec27162_8072_1_1852 H K) ec27162_8072_1_84 ec27162_8072_1_724 :=
  fun (H K : Real) ↦ ec27162_8072_1_7259 H K

omit g in
theorem ec27162_8072_1_7372 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 45035996273705080) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45035996273705080) ec27162_8072_1_501 (ec27162_8072_1_2305 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45035996273705080) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 45035996273705080) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45035996273705080) ec27162_8072_1_501 (ec27162_8072_1_2305 H K)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_501 d) :=
  fun (H K : Real) ↦ ec27162_8072_1_7173 H K

omit g in
theorem ec27162_8072_1_7376 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45035996273705080) ec27162_8072_1_501 (ec27162_8072_1_2305 H K) ec27162_8072_1_206 (ec27162_8072_1_1889 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_7176 H K

omit g in
theorem ec27162_8072_1_7387 :
    ∀ (H B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22356520) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22356520) ec27162_8072_1_452 (ec27162_8072_1_2115 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22356520) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22356520) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22356520) ec27162_8072_1_452 (ec27162_8072_1_2115 H B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_452 d) :=
  fun (H B : Real) ↦ ec27162_8072_1_7283 H B

omit g in
theorem ec27162_8072_1_7392 :
    ∀ (H B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1962504) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1962504) ec27162_8072_1_471 (ec27162_8072_1_1755 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1962504) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1962504) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1962504) ec27162_8072_1_471 (ec27162_8072_1_1755 H B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_471 d) :=
  fun (H B : Real) ↦ ec27162_8072_1_7228 H B

omit g in
theorem ec27162_8072_1_7450 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3084) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3084) ec27162_8072_1_548 (ec27162_8072_1_1847 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3084) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3084) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3084) ec27162_8072_1_548 (ec27162_8072_1_1847 H K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_548 d) :=
  fun (H K : Real) ↦ ec27162_8072_1_7271 H K

omit g in
theorem ec27162_8072_1_7452 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14724) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14724) ec27162_8072_1_485 (ec27162_8072_1_1852 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14724) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14724) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14724) ec27162_8072_1_485 (ec27162_8072_1_1852 H K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_485 d) :=
  fun (H K : Real) ↦ ec27162_8072_1_7236 H K

omit g in
theorem ec27162_8072_1_7483 :
    ∀ (H B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1962504) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1962504) ec27162_8072_1_471 (ec27162_8072_1_1755 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1962504) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1962504) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1962504) ec27162_8072_1_471 (ec27162_8072_1_1755 H B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_471 d) :=
  fun (H B : Real) ↦ ec27162_8072_1_7183 H B

omit g in
theorem ec27162_8072_1_7533 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14724) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14724) ec27162_8072_1_485 (ec27162_8072_1_1852 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14724) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14724) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14724) ec27162_8072_1_485 (ec27162_8072_1_1852 H K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_485 d) :=
  fun (H K : Real) ↦ ec27162_8072_1_7452 H K

omit g in
theorem ec27162_8072_1_7536 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14724) ec27162_8072_1_485 (ec27162_8072_1_1852 H K) ec27162_8072_1_84 ec27162_8072_1_724 :=
  fun (H K : Real) ↦ ec27162_8072_1_7361 H K

omit g in
theorem ec27162_8072_1_7540 :
    ∀ (H B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22356520) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22356520) ec27162_8072_1_452 (ec27162_8072_1_2115 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22356520) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22356520) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22356520) ec27162_8072_1_452 (ec27162_8072_1_2115 H B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_452 d) :=
  fun (H B : Real) ↦ ec27162_8072_1_7387 H B

omit g in
theorem ec27162_8072_1_7541 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 45035996273705080) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45035996273705080) ec27162_8072_1_501 (ec27162_8072_1_2305 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45035996273705080) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 45035996273705080) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45035996273705080) ec27162_8072_1_501 (ec27162_8072_1_2305 H K)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_501 d) :=
  fun (H K : Real) ↦ ec27162_8072_1_7372 H K

omit g in
theorem ec27162_8072_1_7543 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3084) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3084) ec27162_8072_1_548 (ec27162_8072_1_1847 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3084) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3084) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3084) ec27162_8072_1_548 (ec27162_8072_1_1847 H K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_548 d) :=
  fun (H K : Real) ↦ ec27162_8072_1_7450 H K

omit g in
theorem ec27162_8072_1_7547 :
    ∀ (H B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1962504) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1962504) ec27162_8072_1_471 (ec27162_8072_1_1755 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1962504) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1962504) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1962504) ec27162_8072_1_471 (ec27162_8072_1_1755 H B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_471 d) :=
  fun (H B : Real) ↦ ec27162_8072_1_7392 H B

omit g in
theorem ec27162_8072_1_7549 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 33924) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 33924) ec27162_8072_1_536 (ec27162_8072_1_2174 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 33924) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 33924) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 33924) ec27162_8072_1_536 (ec27162_8072_1_2174 H K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_536 d) :=
  fun (H K : Real) ↦ ec27162_8072_1_7343 H K

omit g in
theorem ec27162_8072_1_7558 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45035996273705080) ec27162_8072_1_501 (ec27162_8072_1_2305 H K) ec27162_8072_1_206 (ec27162_8072_1_1889 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_7376 H K

omit g in
theorem ec27162_8072_1_7559 :
    ∀ (H B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1962504) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1962504) ec27162_8072_1_471 (ec27162_8072_1_1755 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1962504) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1962504) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1962504) ec27162_8072_1_471 (ec27162_8072_1_1755 H B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_471 d) :=
  fun (H B : Real) ↦ ec27162_8072_1_7483 H B

/-! ## Lift -/

omit g in
@[reducible] noncomputable def ec27162_10641_1_52 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec27162_10641_1_28

omit g in
@[reducible] noncomputable def ec27162_10641_1_84 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_10641_1_52

omit g in
@[reducible] noncomputable def ec27162_10641_1_93 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_10641_1_52

omit g in
@[reducible] noncomputable def ec27162_10641_1_106 :
    Nat :=
  ec27162_10641_1_84 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_10641_1_152 :
    Nat :=
  ec27162_10641_1_84 ec27162_10641_1_28

omit g in
@[reducible] noncomputable def ec27162_10641_1_168 :
    Nat :=
  ec27162_10641_1_93 ec27162_10641_1_28

omit g in
@[reducible] noncomputable def ec27162_10641_1_216 :
    Nat :=
  Nat.add (nat_lit 0) ec27162_10641_1_152

omit g in
@[reducible] noncomputable def ec27162_10641_1_220 :
    Nat :=
  Nat.mul (nat_lit 10) ec27162_10641_1_168

omit g in
@[reducible] noncomputable def ec27162_10641_1_276 :
    Nat :=
  ec27162_10641_1_18 ec27162_10641_1_216

omit g in
@[reducible] noncomputable def ec27162_10641_1_342 :
    Nat :=
  Nat.add ec27162_10641_1_220 ec27162_10641_1_106

omit g in
theorem ec27162_10641_1_387 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec27162_10641_1_52 ec27162_10641_1_323 ec27162_10641_1_52 ec27162_10641_1_323 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 44) ec27162_10641_1_52 ec27162_10641_1_323

omit g in
@[reducible] noncomputable def ec27162_10641_1_394 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec27162_10641_1_52 ec27162_10641_1_323

omit g in
theorem ec27162_10641_1_696 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec27162_10641_1_52 ec27162_10641_1_323 ec27162_10641_1_28 ec27162_10641_1_156 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 44) ec27162_10641_1_52 ec27162_10641_1_323 ec27162_10641_1_28 ec27162_10641_1_46 ec27162_10641_1_156 ec27162_10641_1_387

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_Padding
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Encoding masks by padded lists

At the target, multiply every mask on the left by the elements of the
padding list. At a helper, first take a small representative modulo
`ℓ^s`. This encoding preserves approximate matches. For a product of
masks the chosen representative may differ from the product of the two
representatives. The padding list supplies a transport between congruent
small representatives in both directions.
-/

section

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport

open ABC.Effective.Fold (Tiny reduceHom reduce reduceHom_reduce)
open OAI.NumberTheory.ABC.Transport OAI.NumberTheory.ABC.Decoder

variable {P : ProbeParameters} {C : Setup P} {L : ℝ}

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma fits_rep (x : Mask P) : FitsLabel (rep x) := by
  exact (fun (i : Fin (ec69537_1574_1_8 P)) (hi : @Ne (Fin (ec69537_1574_1_8 P)) i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P)) ↦ @Eq.mpr (ec69537_1574_1_400 P x i (ec69537_1574_1_406 P x i (ec69537_1574_1_404 P i (ec69537_1574_1_393 P x)))) (ec69537_1574_1_400 P x i (ec69537_1574_1_406 P x i (ec69537_1574_1_405 P x i))) (@id (@Eq Prop (ec69537_1574_1_400 P x i (ec69537_1574_1_406 P x i (ec69537_1574_1_404 P i (ec69537_1574_1_393 P x)))) (ec69537_1574_1_400 P x i (ec69537_1574_1_406 P x i (ec69537_1574_1_405 P x i)))) (@ec69537_1574_1_19 P (ec69537_1574_1_393 P x) x (fun (_a : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) ↦ ec69537_1574_1_400 P x i (ec69537_1574_1_406 P x i (ec69537_1574_1_404 P i _a))) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.rep_star P x))) (@Eq.mpr (ec69537_1574_1_400 P x i (ec69537_1574_1_406 P x i (ec69537_1574_1_405 P x i))) (And (ec69537_1574_1_67 P (ec69537_1574_1_402 P x i)) (ec69537_1574_1_401 P i (ec69537_1574_1_404 P i (ec69537_1574_1_402 P x i)) (ec69537_1574_1_405 P x i))) (@id (@Eq Prop (ec69537_1574_1_400 P x i (ec69537_1574_1_406 P x i (ec69537_1574_1_405 P x i))) (And (ec69537_1574_1_67 P (ec69537_1574_1_402 P x i)) (ec69537_1574_1_401 P i (ec69537_1574_1_404 P i (ec69537_1574_1_402 P x i)) (ec69537_1574_1_405 P x i)))) (@ec69537_1574_1_19 P (ec69537_1574_1_395 P x i) (ec69537_1574_1_402 P x i) (ec69537_1574_1_407 P x i) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.rep.eq_1 P x i))) (@Eq.mpr (And (ec69537_1574_1_67 P (ec69537_1574_1_402 P x i)) (ec69537_1574_1_401 P i (ec69537_1574_1_404 P i (ec69537_1574_1_402 P x i)) (ec69537_1574_1_405 P x i))) (And (ec69537_1574_1_67 P (ec69537_1574_1_399 P x i)) (ec69537_1574_1_401 P i (ec69537_1574_1_404 P i (ec69537_1574_1_399 P x i)) (ec69537_1574_1_405 P x i))) (@id (@Eq Prop (And (ec69537_1574_1_67 P (ec69537_1574_1_402 P x i)) (ec69537_1574_1_401 P i (ec69537_1574_1_404 P i (ec69537_1574_1_402 P x i)) (ec69537_1574_1_405 P x i))) (And (ec69537_1574_1_67 P (ec69537_1574_1_399 P x i)) (ec69537_1574_1_401 P i (ec69537_1574_1_404 P i (ec69537_1574_1_399 P x i)) (ec69537_1574_1_405 P x i)))) (@ec69537_1574_1_19 P (@ec69537_1574_1_9 P (@Eq (Fin (ec69537_1574_1_8 P)) i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P)) (ec69537_1574_1_396 P i) x (ec69537_1574_1_399 P x i)) (ec69537_1574_1_399 P x i) (ec69537_1574_1_407 P x i) (@if_neg (@Eq (Fin (ec69537_1574_1_8 P)) i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P)) (ec69537_1574_1_396 P i) hi (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) x (ec69537_1574_1_399 P x i)))) (@And.intro (ec69537_1574_1_67 P (ec69537_1574_1_399 P x i)) (ec69537_1574_1_401 P i (ec69537_1574_1_404 P i (ec69537_1574_1_399 P x i)) (ec69537_1574_1_405 P x i)) (@OAI.NumberTheory.ABC.Effective.Fold.Tiny.mono (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ec69537_1574_1_399 P x i) (ec69537_1574_1_58 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P ec69537_1574_1_52) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.tiny_reduce P i hi x) (ec69537_1574_1_392 P)) (@OAI.NumberTheory.ABC.Effective.Fold.reduceHom_reduce (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ec69537_1574_1_394 P i) x)))))

namespace Pad

variable (b : Pad C L)

variable {x y : Label P → Mask P}

/-- Pass to canonical representatives, with padding. -/
theorem to_enc (hx : FitsLabel x) :
    CongruentTransport C (fun i j => b.mask j * x i) (fun i j => b.enc i (x P.star) j)
      (delta P) :=
  b.amendment hx (fits_rep (x P.star)) (rep_star _).symm

/-- Pass to any tiny representatives, with padding. -/
theorem of_enc (hx : FitsLabel x) :
    CongruentTransport C (fun i j => b.enc i (x P.star) j) (fun i j => b.mask j * x i)
      (delta P) :=
  b.amendment (fits_rep (x P.star)) hx (rep_star _)

end Pad
end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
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
@[reducible] noncomputable def ec27420_2864_1_534 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55670000) ec27420_2864_1_132 ec27420_2864_1_488

omit hy in
@[reducible] noncomputable def ec27420_2864_1_672 :
    Nat :=
  Nat.add ec27420_2864_1_471 ec27420_2864_1_601

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end


