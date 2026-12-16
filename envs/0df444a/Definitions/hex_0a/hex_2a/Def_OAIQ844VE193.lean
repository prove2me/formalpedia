-- Prove2me | Definitions.hex_0a.hex_2a.Def_OAIQ844VE193
-- name    : OAIQ844VE193
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T18:26:45.998307+00:00
-- url     : https://prove2.me/theorems/0a2aca54-50cd-5b3a-b9d9-dbe7252a12da
-- title:
--   Definitions bundle OAIQ844VE193 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 58 declarations of OpenAI's Lean: 1 definition and 57 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_3569_1_1`.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_GluingCorrection`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/GluingCorrection.lean), [`EffectiveVojta_Jacobian_ShortRows`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ShortRows.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE173`, `OAIQ844VE174` and `OAIQ844VE176` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE208`, `OAIQ844VE209` and `OAIQ844VE210`.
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
import Definitions.hex_49.hex_a7.Def_OAIQ844VE173
import Definitions.hex_92.hex_91.Def_OAIQ844VE174
import Definitions.hex_ab.hex_b4.Def_OAIQ844VE176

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

section
variable {f : WP (Option a.ι) a.s (ZMod p)} (hf : Deg (wt p) (B * lastWeight p a.s) f)
include hf

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_1 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)

end

/-! ## Single correction -/

/-! ## Correcting -/

end Augmented

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_ShortRows
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0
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
theorem ec27162_4222_1_1653 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1369 A D κ H c B S) (Nat.add ec27162_4222_1_621 ec27162_4222_1_649) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_4222_1_1375 A D κ H c B S (ec27162_4222_1_836 A D κ H c S) (ec27162_4222_1_799 A D κ H c S) ec27162_4222_1_621 ec27162_4222_1_649 (ec27162_4222_1_1370 A D κ H c B S ec27162_4222_1_369 (ec27162_4222_1_836 A D κ H c S) (ec27162_4222_1_1232 A D κ H c B S) (ec27162_4222_1_1499 A D κ H c B S)) (ec27162_4222_1_1368 A D κ H c B S ec27162_4222_1_396 (ec27162_4222_1_799 A D κ H c S) (ec27162_4222_1_1307 A D κ H c B S) (ec27162_4222_1_1372 A D κ H c B S)) (ec27162_4222_1_1628 A D κ H c B K S g)

omit g in
theorem ec27162_4222_1_1655 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 158456324954741698926611005440) ec27162_4222_1_498 (ec27162_4222_1_1503 A D κ H c B S) ec27162_4222_1_290 (ec27162_4222_1_1391 A D κ H c B S) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1506 A D κ H c B S ec27162_4222_1_290 (ec27162_4222_1_1342 A D κ H c S) (ec27162_4222_1_1391 A D κ H c B S) (ec27162_4222_1_1632 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1656 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 158456324954741698926611005440) ec27162_4222_1_498 (ec27162_4222_1_1503 A D κ H c B S)) (ec27162_4222_1_1342 A D κ H c S) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_4222_1_498 ec27162_4222_1_290) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1508 A D κ H c B S ec27162_4222_1_290 (ec27162_4222_1_1342 A D κ H c S) (ec27162_4222_1_1391 A D κ H c B S) (ec27162_4222_1_1632 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1668 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1369 A D κ H c B S) (Nat.mul (Nat.succ (nat_lit 49)) ec27162_4222_1_988) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_4222_1_1376 A D κ H c B S ec27162_4222_1_988 Bool.false (nat_lit 49) (ec27162_4222_1_1653 A D κ H c B K S g)

omit g in
theorem ec27162_4222_1_1680 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1369 A D κ H c B S) ec27162_4222_1_1119 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1369 A D κ H c B S) (Nat.add ec27162_4222_1_1006 ec27162_4222_1_1119) (Bool.or Bool.false Bool.false) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_4222_1_1378 A D κ H c B S ec27162_4222_1_1006 ec27162_4222_1_1119 Bool.false Bool.false (ec27162_4222_1_1668 A D κ H c B K S g)

omit g in
theorem ec27162_4222_1_1684 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @Eq.{1} Real (ec27162_4222_1_77 A) (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.cut A) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1505 A D κ H c B S) (Nat.add ec27162_4222_1_789 ec27162_4222_1_753) Bool.false :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1514 A D κ H c B S (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.cut A) (ec27162_4222_1_77 A) ec27162_4222_1_789 ec27162_4222_1_753 (ec27162_4222_1_1504 A D κ H c B S ec27162_4222_1_463 (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.cut A) (ec27162_4222_1_1472 A D κ H c B S) (ec27162_4222_1_1581 A D κ H c B S)) (ec27162_4222_1_1508 A D κ H c B S ec27162_4222_1_437 (ec27162_4222_1_77 A) (ec27162_4222_1_1471 A D κ H c B S) (ec27162_4222_1_1596 A D κ H c B S))

omit g in
theorem ec27162_4222_1_1685 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1505 A D κ H c B S) (Nat.add ec27162_4222_1_789 ec27162_4222_1_753) Bool.false :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1684 A D κ H c B S (ec27162_4222_1_53 A)

omit g in
theorem ec27162_4222_1_1690 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 31691265003861060642072639897600) ec27162_4222_1_664 (ec27162_4222_1_1532 A D κ H c B S)) (ec27162_4222_1_1306 A D κ H c S) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_4222_1_664 ec27162_4222_1_568) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1534 A D κ H c B S ec27162_4222_1_568 (ec27162_4222_1_1306 A D κ H c S) (ec27162_4222_1_1500 A D κ H c B S) (ec27162_4222_1_1635 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1694 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 158456324954741698926611005440) ec27162_4222_1_498 (ec27162_4222_1_1503 A D κ H c B S)) (ec27162_4222_1_1364 A D κ H c S) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_4222_1_498 ec27162_4222_1_240) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1508 A D κ H c B S ec27162_4222_1_240 (ec27162_4222_1_1364 A D κ H c S) (ec27162_4222_1_797 A B) (ec27162_4222_1_1655 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1695 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 158456324954741698926611005440) ec27162_4222_1_498 (ec27162_4222_1_1503 A D κ H c B S)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec27162_4222_1_1364 A D κ H c S)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_4222_1_498 ec27162_4222_1_240) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1504 A D κ H c B S ec27162_4222_1_240 (ec27162_4222_1_1364 A D κ H c S) (ec27162_4222_1_797 A B) (ec27162_4222_1_1655 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1696 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 158456324954741698926611005440) ec27162_4222_1_498 (ec27162_4222_1_1503 A D κ H c B S) ec27162_4222_1_240 (ec27162_4222_1_797 A B) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1506 A D κ H c B S ec27162_4222_1_240 (ec27162_4222_1_1364 A D κ H c S) (ec27162_4222_1_797 A B) (ec27162_4222_1_1655 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1706 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1505 A D κ H c B S) (Nat.mul (Nat.succ (nat_lit 65535)) ec27162_4222_1_1100) Bool.false :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1509 A D κ H c B S ec27162_4222_1_1100 Bool.false (nat_lit 65535) (ec27162_4222_1_1685 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1711 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 158456324954741698926611005440) ec27162_4222_1_498 (ec27162_4222_1_1503 A D κ H c B S) ec27162_4222_1_147 (ec27162_4222_1_627 A B) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1506 A D κ H c B S ec27162_4222_1_147 (ec27162_4222_1_11 A) (ec27162_4222_1_627 A B) (ec27162_4222_1_1696 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1713 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 158456324954741698926611005440) ec27162_4222_1_498 (ec27162_4222_1_1503 A D κ H c B S)) (ec27162_4222_1_11 A) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_4222_1_498 ec27162_4222_1_147) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1508 A D κ H c B S ec27162_4222_1_147 (ec27162_4222_1_11 A) (ec27162_4222_1_627 A B) (ec27162_4222_1_1696 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1717 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1505 A D κ H c B S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec27162_4222_1_1364 A D κ H c S))) (Nat.mul (nat_lit 65536) ec27162_4222_1_634) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1515 A D κ H c B S (ec27162_4222_1_1364 A D κ H c S) ec27162_4222_1_634 (nat_lit 65536) (ec27162_4222_1_1695 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1721 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1505 A D κ H c B S) ec27162_4222_1_1266 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1505 A D κ H c B S) (Nat.add ec27162_4222_1_1108 ec27162_4222_1_1266) (Bool.or Bool.false Bool.true) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1511 A D κ H c B S ec27162_4222_1_1108 ec27162_4222_1_1266 Bool.false Bool.true (ec27162_4222_1_1706 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1723 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 158456324954741698926611005440) ec27162_4222_1_498 (ec27162_4222_1_1503 A D κ H c B S) ec27162_4222_1_76 (ec27162_4222_1_488 A) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1506 A D κ H c B S ec27162_4222_1_76 (ec27162_4222_1_30 B) (ec27162_4222_1_488 A) (ec27162_4222_1_1711 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1724 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 158456324954741698926611005440) ec27162_4222_1_498 (ec27162_4222_1_1503 A D κ H c B S)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec27162_4222_1_30 B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_4222_1_498 ec27162_4222_1_76) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1504 A D κ H c B S ec27162_4222_1_76 (ec27162_4222_1_30 B) (ec27162_4222_1_488 A) (ec27162_4222_1_1711 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1725 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 158456324954741698926611005440) ec27162_4222_1_498 (ec27162_4222_1_1503 A D κ H c B S)) (ec27162_4222_1_30 B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_4222_1_498 ec27162_4222_1_76) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1508 A D κ H c B S ec27162_4222_1_76 (ec27162_4222_1_30 B) (ec27162_4222_1_488 A) (ec27162_4222_1_1711 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1728 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1505 A D κ H c B S) ec27162_4222_1_170 ec27162_4222_1_559 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1505 A D κ H c B S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_4222_1_11 A) ec27162_4222_1_170) (Nat.add ec27162_4222_1_625 ec27162_4222_1_559) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1512 A D κ H c B S (ec27162_4222_1_11 A) ec27162_4222_1_170 ec27162_4222_1_625 ec27162_4222_1_559 (ec27162_4222_1_1713 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1737 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1505 A D κ H c B S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_4222_1_1363 A D κ H c S) ec27162_4222_1_170) ec27162_4222_1_1031 → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec27162_4222_1_1364 A D κ H c S)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_4222_1_1363 A D κ H c S) ec27162_4222_1_170) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1505 A D κ H c B S) (Nat.add ec27162_4222_1_656 ec27162_4222_1_1031) Bool.true :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1513 A D κ H c B S (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec27162_4222_1_1364 A D κ H c S)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_4222_1_1363 A D κ H c S) ec27162_4222_1_170) ec27162_4222_1_656 ec27162_4222_1_1031 (ec27162_4222_1_1717 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1738 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 158456324954741698926611005440) ec27162_4222_1_498 (ec27162_4222_1_1503 A D κ H c B S)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec27162_4222_1_111 A)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_4222_1_498 ec27162_4222_1_22) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1504 A D κ H c B S ec27162_4222_1_22 (ec27162_4222_1_111 A) ec27162_4222_1_303 (ec27162_4222_1_1723 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1740 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 158456324954741698926611005440) ec27162_4222_1_498 (ec27162_4222_1_1503 A D κ H c B S) ec27162_4222_1_22 ec27162_4222_1_303 :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1506 A D κ H c B S ec27162_4222_1_22 (ec27162_4222_1_111 A) ec27162_4222_1_303 (ec27162_4222_1_1723 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1745 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1505 A D κ H c B S) (ec27162_4222_1_1364 A D κ H c S) ec27162_4222_1_645 → @LT.lt.{0} Real Real.instLT (ec27162_4222_1_30 B) (ec27162_4222_1_1364 A D κ H c S) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1505 A D κ H c B S) (Nat.add ec27162_4222_1_575 ec27162_4222_1_645) Bool.true :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1513 A D κ H c B S (ec27162_4222_1_30 B) (ec27162_4222_1_1364 A D κ H c S) ec27162_4222_1_575 ec27162_4222_1_645 (ec27162_4222_1_1724 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1760 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 158456324954741698926611005440) ec27162_4222_1_498 (ec27162_4222_1_1503 A D κ H c B S)) ec27162_4222_1_102 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_4222_1_498 (nat_lit 1)) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1508 A D κ H c B S (nat_lit 1) ec27162_4222_1_102 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 158456324954741698926611005440)) (ec27162_4222_1_1740 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1761 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 158456324954741698926611005440) ec27162_4222_1_498 (ec27162_4222_1_1503 A D κ H c B S)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec27162_4222_1_102) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_4222_1_498 (nat_lit 1)) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1504 A D κ H c B S (nat_lit 1) ec27162_4222_1_102 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 158456324954741698926611005440)) (ec27162_4222_1_1740 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1763 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1505 A D κ H c B S) (ec27162_4222_1_30 B) ec27162_4222_1_580 → @LE.le.{0} Real Real.instLE (ec27162_4222_1_111 A) (ec27162_4222_1_30 B) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1505 A D κ H c B S) (Nat.add ec27162_4222_1_546 ec27162_4222_1_580) Bool.false :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1510 A D κ H c B S (ec27162_4222_1_111 A) (ec27162_4222_1_30 B) ec27162_4222_1_546 ec27162_4222_1_580 (ec27162_4222_1_1738 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1772 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1505 A D κ H c B S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec27162_4222_1_102) (Nat.mul (nat_lit 1048576) ec27162_4222_1_532) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec27162_4222_1_1505 A D κ H c B S) ec27162_4222_1_102 ec27162_4222_1_532 (nat_lit 1048576) (ec27162_4222_1_1760 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1773 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1505 A D κ H c B S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec27162_4222_1_102)) (Nat.mul (nat_lit 18446744073709551616) ec27162_4222_1_519) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1515 A D κ H c B S ec27162_4222_1_102 ec27162_4222_1_519 (nat_lit 18446744073709551616) (ec27162_4222_1_1761 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1777 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 158456324954741698926611005440) ec27162_4222_1_498 (Nat.add (Nat.add ec27162_4222_1_1416 ec27162_4222_1_1456) (Nat.mul (Nat.succ n) (Nat.add (Nat.mul (nat_lit 2) ec27162_4222_1_663) ec27162_4222_1_812)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 158456324954741698926611005440) ec27162_4222_1_498 (ec27162_4222_1_1503 A D κ H c B S)) (Nat.add ec27162_4222_1_1416 ec27162_4222_1_1456) s → @LE.le.{0} Real Real.instLE (ec27162_4222_1_1363 A D κ H c S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec27162_4222_1_1342 A D κ H c S)) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 158456324954741698926611005440) ec27162_4222_1_498 (ec27162_4222_1_1503 A D κ H c B S) (Nat.add ec27162_4222_1_1416 ec27162_4222_1_1456) (ec27162_4222_1_1363 A D κ H c S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec27162_4222_1_1342 A D κ H c S)) ec27162_4222_1_812 (Nat.mul (nat_lit 2) ec27162_4222_1_663) (ec27162_4222_1_1582 A D κ H c B S) (ec27162_4222_1_1693 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1778 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 158456324954741698926611005440) ec27162_4222_1_498 (Nat.add (Nat.add ec27162_4222_1_1416 ec27162_4222_1_1456) (Nat.mul (Nat.succ (nat_lit 32767)) (Nat.add (Nat.mul (nat_lit 2) ec27162_4222_1_663) ec27162_4222_1_812)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 158456324954741698926611005440) ec27162_4222_1_498 (ec27162_4222_1_1503 A D κ H c B S)) (Nat.add ec27162_4222_1_1416 ec27162_4222_1_1456) s → @LE.le.{0} Real Real.instLE (ec27162_4222_1_1363 A D κ H c S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec27162_4222_1_1342 A D κ H c S)) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1777 A D κ H c B S (nat_lit 32767)

omit g in
theorem ec27162_4222_1_1779 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 158456324954741698926611005440) ec27162_4222_1_498 (ec27162_4222_1_1503 A D κ H c B S)) (Nat.add ec27162_4222_1_1416 ec27162_4222_1_1456) s → @LE.le.{0} Real Real.instLE (ec27162_4222_1_1363 A D κ H c S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec27162_4222_1_1342 A D κ H c S)) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1778 A D κ H c B S (@Eq.refl.{1} Bool Bool.true)

omit g in
theorem ec27162_4222_1_1780 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 158456324954741698926611005440) ec27162_4222_1_498 (ec27162_4222_1_1503 A D κ H c B S)) (Nat.add ec27162_4222_1_1416 ec27162_4222_1_1456) Bool.true → @LE.le.{0} Real Real.instLE (ec27162_4222_1_1363 A D κ H c S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec27162_4222_1_1342 A D κ H c S)) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1779 A D κ H c B S Bool.true

omit g in
theorem ec27162_4222_1_1794 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1505 A D κ H c B S) (ec27162_4222_1_11 A) ec27162_4222_1_625 → @LT.lt.{0} Real Real.instLT ec27162_4222_1_179 (ec27162_4222_1_11 A) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1505 A D κ H c B S) (Nat.add ec27162_4222_1_566 ec27162_4222_1_625) Bool.true :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1513 A D κ H c B S ec27162_4222_1_179 (ec27162_4222_1_11 A) ec27162_4222_1_566 ec27162_4222_1_625 (ec27162_4222_1_1773 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1845 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1505 A D κ H c B S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_4222_1_1363 A D κ H c S) ec27162_4222_1_170) (Nat.add ec27162_4222_1_812 ec27162_4222_1_559) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1512 A D κ H c B S (ec27162_4222_1_1363 A D κ H c S) ec27162_4222_1_170 ec27162_4222_1_812 ec27162_4222_1_559 (ec27162_4222_1_1582 A D κ H c B S) (ec27162_4222_1_1772 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1875 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 31691265003861060642072639897600) ec27162_4222_1_664 (ec27162_4222_1_1532 A D κ H c B S)) (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.cut A) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_4222_1_664 ec27162_4222_1_349) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1534 A D κ H c B S ec27162_4222_1_349 (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.cut A) (ec27162_4222_1_1242 A D κ H c B S) (ec27162_4222_1_1864 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1891 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 31691265003861060642072639897600) ec27162_4222_1_664 (ec27162_4222_1_1532 A D κ H c B S)) (ec27162_4222_1_809 A D κ H c S) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_4222_1_664 ec27162_4222_1_270) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1534 A D κ H c B S ec27162_4222_1_270 (ec27162_4222_1_809 A D κ H c S) (ec27162_4222_1_1107 A D κ H c B S) (ec27162_4222_1_1877 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1895 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @LT.lt.{0} Real Real.instLT (ec27162_4222_1_30 B) (ec27162_4222_1_1364 A D κ H c S) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1505 A D κ H c B S) (Nat.add ec27162_4222_1_575 ec27162_4222_1_645) Bool.true :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1745 A D κ H c B S (ec27162_4222_1_1694 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1909 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1535 A D κ H c B S) (ec27162_4222_1_1306 A D κ H c S) ec27162_4222_1_974 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1535 A D κ H c B S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_4222_1_809 A D κ H c S) (ec27162_4222_1_1306 A D κ H c S)) (Nat.add ec27162_4222_1_824 ec27162_4222_1_974) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1539 A D κ H c B S (ec27162_4222_1_809 A D κ H c S) (ec27162_4222_1_1306 A D κ H c S) ec27162_4222_1_824 ec27162_4222_1_974 (ec27162_4222_1_1891 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1920 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @LE.le.{0} Real Real.instLE (ec27162_4222_1_111 A) (ec27162_4222_1_30 B) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1505 A D κ H c B S) (Nat.add ec27162_4222_1_546 ec27162_4222_1_580) Bool.false :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1763 A D κ H c B S (ec27162_4222_1_1725 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1921 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1505 A D κ H c B S) (Nat.add ec27162_4222_1_546 ec27162_4222_1_580) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_4222_1_1920 A D κ H c B S (ec27162_4222_1_469 A D κ H c B K g)

omit g in
theorem ec27162_4222_1_1928 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1505 A D κ H c B S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_4222_1_11 A) ec27162_4222_1_170) (Nat.add ec27162_4222_1_625 ec27162_4222_1_559) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1728 A D κ H c B S (ec27162_4222_1_1772 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1929 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @LT.lt.{0} Real Real.instLT ec27162_4222_1_179 (ec27162_4222_1_11 A) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1505 A D κ H c B S) (Nat.add ec27162_4222_1_566 ec27162_4222_1_625) Bool.true :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1794 A D κ H c B S (ec27162_4222_1_1713 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1930 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1505 A D κ H c B S) (Nat.mul (Nat.succ (nat_lit 2147483647)) ec27162_4222_1_917) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_4222_1_1509 A D κ H c B S ec27162_4222_1_917 Bool.false (nat_lit 2147483647) (ec27162_4222_1_1921 A D κ H c B K S g)

omit g in
theorem ec27162_4222_1_1939 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1505 A D κ H c B S) ec27162_4222_1_1145 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1505 A D κ H c B S) (Nat.add ec27162_4222_1_955 ec27162_4222_1_1145) (Bool.or Bool.false Bool.true) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_4222_1_1511 A D κ H c B S ec27162_4222_1_955 ec27162_4222_1_1145 Bool.false Bool.true (ec27162_4222_1_1930 A D κ H c B K S g)

omit g in
theorem ec27162_4222_1_1971 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec27162_4222_1_1364 A D κ H c S)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_4222_1_1363 A D κ H c S) ec27162_4222_1_170) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1505 A D κ H c B S) (Nat.add ec27162_4222_1_656 ec27162_4222_1_1031) Bool.true :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1737 A D κ H c B S (ec27162_4222_1_1845 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1974 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1505 A D κ H c B S) (Nat.add ec27162_4222_1_656 ec27162_4222_1_1031) Bool.true :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1971 A D κ H c B S ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec27162_4222_1_1363 A D κ H c S)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec27162_4222_1_1359 A D κ H c S)).1)

omit g in
theorem ec27162_4222_1_1982 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1505 A D κ H c B S) (Nat.mul (Nat.succ (nat_lit 32767)) ec27162_4222_1_1165) Bool.true :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1509 A D κ H c B S ec27162_4222_1_1165 Bool.true (nat_lit 32767) (ec27162_4222_1_1974 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1987 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1505 A D κ H c B S) (Nat.add ec27162_4222_1_566 ec27162_4222_1_625) Bool.true :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_4222_1_1929 A D κ H c B S (ec27162_4222_1_1615 A D κ H c B K g)

omit g in
theorem ec27162_4222_1_1992 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1505 A D κ H c B S) ec27162_4222_1_1230 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1505 A D κ H c B S) (Nat.add ec27162_4222_1_1179 ec27162_4222_1_1230) (Bool.or Bool.true Bool.true) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1511 A D κ H c B S ec27162_4222_1_1179 ec27162_4222_1_1230 Bool.true Bool.true (ec27162_4222_1_1982 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1994 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @LT.lt.{0} Real Real.instLT (ec27162_4222_1_141 A) (ec27162_4222_1_335 A) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1505 A D κ H c B S) (Nat.add ec27162_4222_1_781 ec27162_4222_1_945) Bool.true :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1513 A D κ H c B S (ec27162_4222_1_141 A) (ec27162_4222_1_335 A) ec27162_4222_1_781 ec27162_4222_1_945 (ec27162_4222_1_1515 A D κ H c B S (ec27162_4222_1_77 A) ec27162_4222_1_749 (nat_lit 65536) (ec27162_4222_1_1504 A D κ H c B S ec27162_4222_1_437 (ec27162_4222_1_77 A) (ec27162_4222_1_1471 A D κ H c B S) (ec27162_4222_1_1596 A D κ H c B S))) (ec27162_4222_1_1928 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1995 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1505 A D κ H c B S) (Nat.mul (Nat.succ (nat_lit 2147483646)) ec27162_4222_1_946) Bool.true :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_4222_1_1509 A D κ H c B S ec27162_4222_1_946 Bool.true (nat_lit 2147483646) (ec27162_4222_1_1987 A D κ H c B K S g)

omit g in
theorem ec27162_4222_1_1996 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1505 A D κ H c B S) (Nat.add ec27162_4222_1_781 ec27162_4222_1_945) Bool.true :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1994 A D κ H c B S (ec27162_4222_1_391 A)

omit g in
theorem ec27162_4222_1_2008 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1535 A D κ H c B S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_4222_1_809 A D κ H c S) (ec27162_4222_1_1306 A D κ H c S)) (Nat.add ec27162_4222_1_824 ec27162_4222_1_974) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1909 A D κ H c B S (ec27162_4222_1_1690 A D κ H c B S)

omit g in
theorem ec27162_4222_1_2102 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1505 A D κ H c B S) (Nat.add ec27162_4222_1_955 ec27162_4222_1_1145) (Bool.or Bool.false Bool.true) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_4222_1_1939 A D κ H c B K S g (ec27162_4222_1_1996 A D κ H c B S)

omit g in
theorem ec27162_4222_1_2136 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1505 A D κ H c B S) (Nat.add ec27162_4222_1_1108 ec27162_4222_1_1266) (Bool.or Bool.false Bool.true) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_4222_1_1721 A D κ H c B S (ec27162_4222_1_2102 A D κ H c B K S g)

omit g in
theorem ec27162_4222_1_2138 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1505 A D κ H c B S) ec27162_4222_1_1343 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1505 A D κ H c B S) (Nat.add ec27162_4222_1_1353 ec27162_4222_1_1343) (Bool.or Bool.true Bool.true) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_4222_1_1511 A D κ H c B S ec27162_4222_1_1353 ec27162_4222_1_1343 Bool.true Bool.true (ec27162_4222_1_2136 A D κ H c B K S g)

end Setup

/-! ## Target -/

/-! ## Lift -/

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation
end
end


