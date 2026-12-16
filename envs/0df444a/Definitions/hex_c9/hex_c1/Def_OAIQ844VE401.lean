-- Prove2me | Definitions.hex_c9.hex_c1.Def_OAIQ844VE401
-- name    : OAIQ844VE401
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T22:19:04.228765+00:00
-- url     : https://prove2.me/theorems/c9c1dbfa-f215-5199-be4a-0d88a50f7850
-- title:
--   Definitions bundle OAIQ844VE401 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 319 declarations of OpenAI's Lean: 319 definitions. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_135`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_6895_1_1000`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_6895_1_1001`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_6895_1_1002`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_6895_1_1003`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_6895_1_1004`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_6895_1_1005`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_6895_1_1006`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_6895_1_1007`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_6895_1_1008`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_6895_1_1009`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_6895_1_1010`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_6895_1_1011`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_6895_1_1012`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_6895_1_1013`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_6895_1_1014`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_6895_1_1015`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_6895_1_1016`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_6895_1_1017`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_6895_1_1018`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_6895_1_1019`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_6895_1_1020`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_6895_1_1021`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_6895_1_1022`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_6895_1_1023`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_6895_1_1024`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_6895_1_1025`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_6895_1_1026`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_6895_1_1027`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_6895_1_1028`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_6895_1_1029`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_6895_1_1042`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_6895_1_1043`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_6895_1_1046`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_6895_1_1047`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_6895_1_1048`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_6895_1_1049`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_6895_1_1050`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_6895_1_1051`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_6895_1_1054` and 279 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_GluingCorrection`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/GluingCorrection.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE393` and `OAIQ844VE394` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE408`, `OAIQ844VE409` and `OAIQ844VE410`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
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
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Perfect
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
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.WittVector.Identities
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_67.hex_1c.Def_OAIQ844VE393
import Definitions.hex_d3.hex_30.Def_OAIQ844VE394

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_GluingCorrection
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraQR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier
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
@[reducible] noncomputable def ec73929_4268_1_135 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73929_4268_1_132

end

/-! ## Single correction -/

/-! ## Correcting -/

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_830 :
    (p : Nat) → Fact (Nat.Prime p) → CommSemiring.{0} (ZMod p) :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_726 p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_907 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (V : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0)) ↦ ec73929_6895_1_796 B K H a p ec_h0 V

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_908 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → Fact (Nat.Prime p) → (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) → @AlgHom.{0, 0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p)) (@AddMonoidAlgebra.semiring.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@Finsupp.instAddMonoid.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) Nat Nat.instAddMonoid)) (@CommSemiring.toSemiring.{0} (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@AddMonoidAlgebra.algebra.{0, 0, 0} (ZMod p) (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p)) (@CommSemiring.toSemiring.{0} (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@Algebra.id.{0} (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@Finsupp.instAddMonoid.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) Nat Nat.instAddMonoid)) (ec73929_6895_1_54 p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (x₀ : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) ↦ ec73929_6895_1_799 B K H a p ec_h0 x₀

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_909 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (W' : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0)) ↦ ec73929_6895_1_798 B K H a p ec_h0 W'

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_910 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0) → ZMod p :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (V : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0)) ↦ ec73929_6895_1_808 B K H a p ec_h0 V

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_911 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → Fact (Nat.Prime p) → (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) → ZMod p :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (x₀ : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) ↦ ec73929_6895_1_803 B K H a p ec_h0 x₀

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_912 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (W' : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0)) ↦ ec73929_6895_1_809 B K H a p ec_h0 W'

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_913 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → Fact (Nat.Prime p) → (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) → ZMod p :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (x₀ : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) ↦ ec73929_6895_1_807 B K H a p ec_h0 x₀

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_914 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (W' : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0)) ↦ ec73929_6895_1_797 B K H a p ec_h0 W'

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_915 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → (I : Type) → Fintype.{0} I → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_247 B K H a) (ZMod p) (ec73929_6895_1_235 p ec_h0)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_247 B K H a) (ZMod p) (ec73929_6895_1_235 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (I : Type) (fin : Fintype.{0} I) ↦ ec73929_6895_1_812 B K H a p ec_h0 I fin

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_916 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0) → ZMod p → ZMod p :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (x₀ : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) (V : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0)) ↦ ec73929_6895_1_810 B K H a p ec_h0 x₀ V

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_917 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → Fact (Nat.Prime p) → (I : Type) → Fintype.{0} I → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_247 B K H a) (ZMod p) (ec73929_6895_1_35 p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_247 B K H a) (ZMod p) (ec73929_6895_1_35 p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (I : Type) (fin : Fintype.{0} I) ↦ ec73929_6895_1_813 B K H a p ec_h0 I fin

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_918 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → (I : Type) → Fintype.{0} I → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_247 B K H a) (ZMod p) (ec73929_6895_1_235 p ec_h0)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_247 B K H a) (ZMod p) (ec73929_6895_1_235 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (I : Type) (fin : Fintype.{0} I) ↦ ec73929_6895_1_814 B K H a p ec_h0 I fin

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_919 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0) → ZMod p :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (x₀ : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) (V : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0)) ↦ ec73929_6895_1_811 B K H a p ec_h0 x₀ V

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_920 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → (I : Type) → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) → I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (I : Type) (M : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) (Y : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) ↦ ec73929_6895_1_816 B K H a p ec_h0 I M Y

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_921 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → (I : Type) → Fintype.{0} I → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_247 B K H a) (ZMod p) (ec73929_6895_1_235 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (I : Type) (fin : Fintype.{0} I) (M : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) (Y : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) ↦ ec73929_6895_1_819 B K H a p ec_h0 I fin M Y

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_922 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → (I : Type) → Fintype.{0} I → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (I : Type) (fin : Fintype.{0} I) (M : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) (Y : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) ↦ ec73929_6895_1_818 B K H a p ec_h0 I fin M Y

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_923 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → (I : Type) → Fintype.{0} I → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_247 B K H a) (ZMod p) (ec73929_6895_1_235 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (I : Type) (fin : Fintype.{0} I) (M : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) (Y : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) ↦ ec73929_6895_1_817 B K H a p ec_h0 I fin M Y

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_924 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → (I : Type) → Fintype.{0} I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0) → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (I : Type) (fin : Fintype.{0} I) (W' : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0)) (M : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) (Y : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) ↦ ec73929_6895_1_822 B K H a p ec_h0 I fin W' M Y

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_925 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → (I : Type) → Fintype.{0} I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0) → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (I : Type) (fin : Fintype.{0} I) (W' : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0)) (M : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) (Y : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) ↦ ec73929_6895_1_823 B K H a p ec_h0 I fin W' M Y

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_926 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → (I : Type) → Fintype.{0} I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0) → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (I : Type) (fin : Fintype.{0} I) (W' : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0)) (M : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) (Y : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) ↦ ec73929_6895_1_820 B K H a p ec_h0 I fin W' M Y

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_932 :
    (p : Nat) → Fact (Nat.Prime p) → CommSemiring.{0} (ZMod p) :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_830 p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_940 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → {σ : Type} → Nat → Prod.{0, 0} σ (Fin (ec73929_6895_1_39 B K H a)) → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ @ec73929_6895_1_836 B K H a

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_941 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Nat :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_6895_1_843 B K H a

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_942 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_6895_1_839 B K H a

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_943 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_6895_1_844 B K H a

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_944 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_6895_1_838 B K H a

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_945 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → @MvPolynomial.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) Int Int.instCommSemiring :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_6895_1_837 B K H a

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_946 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) → Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_6895_1_845 B K H a

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_948 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_6895_1_842 B K H a

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_949 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Nat → Nat :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ ec73929_6895_1_860 B K H a p

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_950 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Nat → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ ec73929_6895_1_846 B K H a p

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_952 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Nat → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ ec73929_6895_1_848 B K H a p

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_954 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Nat → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ ec73929_6895_1_853 B K H a p

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_955 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → Add.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ ec73929_6895_1_852 B K H a p

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_956 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ ec73929_6895_1_856 B K H a p

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_957 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Nat → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ ec73929_6895_1_855 B K H a p

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_959 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Nat → Nat :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ ec73929_6895_1_851 B K H a p

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_960 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → FunLike.{1, 1, 1} (@AlgHom.{0, 0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p)) (ZMod p) (ec73929_6895_1_35 p) (ec73929_6895_1_143 B K H a p) (ec73929_6895_1_55 p) (ec73929_6895_1_166 B K H a p) (ec73929_6895_1_54 p)) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p)) (ZMod p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ ec73929_6895_1_850 B K H a p

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_961 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ ec73929_6895_1_861 B K H a p

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_962 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → Mul.{0} (@AddMonoidAlgebra.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_39 B K H a))) Nat ec73929_6895_1_18) (ec73929_6895_1_55 p)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ ec73929_6895_1_857 B K H a p

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_964 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Nat → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ ec73929_6895_1_858 B K H a p

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_967 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_900 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_969 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → Fact (Nat.Prime p) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_868 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_970 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → NonUnitalNonAssocSemiring.{0} (@AddMonoidAlgebra.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_39 B K H a))) Nat ec73929_6895_1_18) (ec73929_6895_1_71 p ec_h0)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_887 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_971 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @Module.{0, 0} (ZMod p) (@AddMonoidAlgebra.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_39 B K H a))) Nat ec73929_6895_1_18) (ec73929_6895_1_71 p ec_h0)) (ec73929_6895_1_71 p ec_h0) (@AddMonoidAlgebra.instAddCommMonoid.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_39 B K H a))) Nat ec73929_6895_1_18) (ec73929_6895_1_71 p ec_h0)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_871 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_972 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @AlgHom.{0, 0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a) (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a) (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0))) (@AddMonoidAlgebra.semiring.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@Finsupp.instAddMonoid.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) Nat Nat.instAddMonoid)) (@AddMonoidAlgebra.semiring.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@Finsupp.instAddMonoid.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) Nat Nat.instAddMonoid)) (@AddMonoidAlgebra.algebra.{0, 0, 0} (ZMod p) (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0))) (@CommSemiring.toSemiring.{0} (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@Algebra.id.{0} (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@Finsupp.instAddMonoid.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) Nat Nat.instAddMonoid)) (@AddMonoidAlgebra.algebra.{0, 0, 0} (ZMod p) (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0))) (@CommSemiring.toSemiring.{0} (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@Algebra.id.{0} (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@Finsupp.instAddMonoid.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) Nat Nat.instAddMonoid)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_897 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_973 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → Fact (Nat.Prime p) → (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int) → Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → OAI.NumberTheory.ABC.Witt.W.{0} p (ec73929_6895_1_39 B K H a) (ZMod p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_867 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_974 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → NonUnitalNonAssocSemiring.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_881 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_975 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → Fact (Nat.Prime p) → Int → OAI.NumberTheory.ABC.Witt.W.{0} p (ec73929_6895_1_39 B K H a) (ZMod p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_890 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_976 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_874 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_977 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → Nat → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_883 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_978 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_882 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_980 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @DistribMulAction.{0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@Semiring.toMonoid.{0} (ZMod p) (ec73929_6895_1_71 p ec_h0)) (@AddCommMonoid.toAddMonoid.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@Semiring.toAddCommMonoid.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (ec73929_6895_1_151 B K H a p ec_h0))) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_893 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_981 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → NonUnitalNonAssocSemiring.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) → AddCommMonoid.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_895 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_982 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_899 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_983 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_891 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_984 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @Module.{0, 0} (ZMod p) (@AddMonoidAlgebra.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) Nat ec73929_6895_1_18) (ec73929_6895_1_71 p ec_h0)) (ec73929_6895_1_71 p ec_h0) (@AddMonoidAlgebra.instAddCommMonoid.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) Nat ec73929_6895_1_18) (ec73929_6895_1_71 p ec_h0)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_870 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_985 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → Fact (Nat.Prime p) → (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) → @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → OAI.NumberTheory.ABC.Witt.W.{0} p (ec73929_6895_1_39 B K H a) (ZMod p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_880 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_987 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → AddCommMonoid.{0} (@AddMonoidAlgebra.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) Nat ec73929_6895_1_18) (ec73929_6895_1_71 p ec_h0)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_866 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_988 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @Algebra.{0, 0} Int (@AddMonoidAlgebra.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) Nat ec73929_6895_1_18) (ec73929_6895_1_71 p ec_h0)) Int.instCommSemiring (@AddMonoidAlgebra.semiring.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) Nat ec73929_6895_1_18) (ec73929_6895_1_71 p ec_h0) (ec73929_6895_1_135 B K H a)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_879 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_989 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → NonUnitalNonAssocSemiring.{0} (@AddMonoidAlgebra.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) Nat ec73929_6895_1_18) (ec73929_6895_1_71 p ec_h0)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_873 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_990 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → Semiring.{0} (@AddMonoidAlgebra.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) Nat ec73929_6895_1_18) (ec73929_6895_1_71 p ec_h0)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_886 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_991 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_877 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_992 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_876 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_993 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → Add.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_878 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_994 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → {p_1 : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → Prop} → (@Exists.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) fun (x : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) ↦ p_1 x) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ @ec73929_6895_1_892 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_995 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @DistribMulAction.{0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@Semiring.toMonoid.{0} (ZMod p) (ec73929_6895_1_71 p ec_h0)) (@AddCommMonoid.toAddMonoid.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@Semiring.toAddCommMonoid.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (ec73929_6895_1_155 B K H a p ec_h0))) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_863 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_996 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → FunLike.{1, 1, 1} (@AlgHom.{0, 0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (ec73929_6895_1_59 p ec_h0) (ec73929_6895_1_155 B K H a p ec_h0) (ec73929_6895_1_151 B K H a p ec_h0) (ec73929_6895_1_181 B K H a p ec_h0) (ec73929_6895_1_178 B K H a p ec_h0)) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_888 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_998 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_889 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_999 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_885 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1000 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_884 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1001 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → NonUnitalNonAssocSemiring.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_869 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1002 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → Mul.{0} (@AddMonoidAlgebra.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) Nat ec73929_6895_1_18) (ec73929_6895_1_71 p ec_h0)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_865 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1003 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → Fact (Nat.Prime p) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_875 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1004 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → Fact (Nat.Prime p) → (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) → @AlgHom.{0, 0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p)) (@AddMonoidAlgebra.semiring.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@Finsupp.instAddMonoid.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) Nat Nat.instAddMonoid)) (@CommSemiring.toSemiring.{0} (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@AddMonoidAlgebra.algebra.{0, 0, 0} (ZMod p) (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p)) (@CommSemiring.toSemiring.{0} (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@Algebra.id.{0} (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@Finsupp.instAddMonoid.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) Nat Nat.instAddMonoid)) (ec73929_6895_1_54 p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (x₀ : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) ↦ ec73929_6895_1_908 B K H a p ec_h0 x₀

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1005 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (V : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0)) ↦ ec73929_6895_1_901 B K H a p ec_h0 V

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1006 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (W' : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0)) ↦ ec73929_6895_1_912 B K H a p ec_h0 W'

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1007 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (V : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0)) ↦ ec73929_6895_1_907 B K H a p ec_h0 V

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1008 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0) → ZMod p → ZMod p :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (V : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0)) ↦ ec73929_6895_1_906 B K H a p ec_h0 V

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1009 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (W' : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0)) ↦ ec73929_6895_1_902 B K H a p ec_h0 W'

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1010 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (W' : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0)) ↦ ec73929_6895_1_903 B K H a p ec_h0 W'

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1011 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (W' : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0)) ↦ ec73929_6895_1_904 B K H a p ec_h0 W'

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1012 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (W' : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0)) ↦ ec73929_6895_1_909 B K H a p ec_h0 W'

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1013 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0) → ZMod p :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (V : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0)) ↦ ec73929_6895_1_910 B K H a p ec_h0 V

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1014 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → Fact (Nat.Prime p) → (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) → ZMod p :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (x₀ : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) ↦ ec73929_6895_1_913 B K H a p ec_h0 x₀

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1015 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (W' : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0)) ↦ ec73929_6895_1_914 B K H a p ec_h0 W'

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1016 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → Fact (Nat.Prime p) → (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) → ZMod p :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (x₀ : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) ↦ ec73929_6895_1_911 B K H a p ec_h0 x₀

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1017 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (W' : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0)) ↦ ec73929_6895_1_905 B K H a p ec_h0 W'

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1018 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0) → ZMod p → ZMod p :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (x₀ : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) (V : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0)) ↦ ec73929_6895_1_916 B K H a p ec_h0 x₀ V

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1019 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0) → ZMod p :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (x₀ : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) (V : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0)) ↦ ec73929_6895_1_919 B K H a p ec_h0 x₀ V

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1020 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → Fact (Nat.Prime p) → (I : Type) → Fintype.{0} I → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_247 B K H a) (ZMod p) (ec73929_6895_1_35 p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_247 B K H a) (ZMod p) (ec73929_6895_1_35 p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (I : Type) (fin : Fintype.{0} I) ↦ ec73929_6895_1_917 B K H a p ec_h0 I fin

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1021 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → (I : Type) → Fintype.{0} I → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_247 B K H a) (ZMod p) (ec73929_6895_1_235 p ec_h0)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_247 B K H a) (ZMod p) (ec73929_6895_1_235 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (I : Type) (fin : Fintype.{0} I) ↦ ec73929_6895_1_918 B K H a p ec_h0 I fin

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1022 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → (I : Type) → Fintype.{0} I → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_247 B K H a) (ZMod p) (ec73929_6895_1_235 p ec_h0)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_247 B K H a) (ZMod p) (ec73929_6895_1_235 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (I : Type) (fin : Fintype.{0} I) ↦ ec73929_6895_1_915 B K H a p ec_h0 I fin

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1023 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → (I : Type) → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) → I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (I : Type) (M : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) (Y : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) ↦ ec73929_6895_1_920 B K H a p ec_h0 I M Y

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1024 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → (I : Type) → Fintype.{0} I → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (I : Type) (fin : Fintype.{0} I) (M : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) (Y : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) ↦ ec73929_6895_1_922 B K H a p ec_h0 I fin M Y

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1025 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → (I : Type) → Fintype.{0} I → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_247 B K H a) (ZMod p) (ec73929_6895_1_235 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (I : Type) (fin : Fintype.{0} I) (M : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) (Y : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) ↦ ec73929_6895_1_921 B K H a p ec_h0 I fin M Y

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1026 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → (I : Type) → Fintype.{0} I → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_247 B K H a) (ZMod p) (ec73929_6895_1_235 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (I : Type) (fin : Fintype.{0} I) (M : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) (Y : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) ↦ ec73929_6895_1_923 B K H a p ec_h0 I fin M Y

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1027 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → (I : Type) → Fintype.{0} I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0) → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (I : Type) (fin : Fintype.{0} I) (W' : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0)) (M : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) (Y : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) ↦ ec73929_6895_1_925 B K H a p ec_h0 I fin W' M Y

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1028 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → (I : Type) → Fintype.{0} I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0) → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (I : Type) (fin : Fintype.{0} I) (W' : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0)) (M : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) (Y : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) ↦ ec73929_6895_1_926 B K H a p ec_h0 I fin W' M Y

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1029 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → (I : Type) → Fintype.{0} I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0) → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (I : Type) (fin : Fintype.{0} I) (W' : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0)) (M : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) (Y : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) ↦ ec73929_6895_1_924 B K H a p ec_h0 I fin W' M Y

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1042 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_6895_1_944 B K H a

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1043 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_6895_1_943 B K H a

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1046 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Nat :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_6895_1_941 B K H a

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1047 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → {σ : Type} → Nat → Prod.{0, 0} σ (Fin (ec73929_6895_1_39 B K H a)) → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ @ec73929_6895_1_940 B K H a

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1048 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_6895_1_942 B K H a

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1049 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) → Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_6895_1_946 B K H a

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1050 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → @MvPolynomial.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) Int Int.instCommSemiring :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_6895_1_945 B K H a

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1051 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_6895_1_948 B K H a

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1054 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → FunLike.{1, 1, 1} (@AlgHom.{0, 0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p)) (ZMod p) (ec73929_6895_1_35 p) (ec73929_6895_1_143 B K H a p) (ec73929_6895_1_55 p) (ec73929_6895_1_166 B K H a p) (ec73929_6895_1_54 p)) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p)) (ZMod p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ ec73929_6895_1_960 B K H a p

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1055 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Nat → Nat :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ ec73929_6895_1_949 B K H a p

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1057 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → Add.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ ec73929_6895_1_955 B K H a p

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1058 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ ec73929_6895_1_956 B K H a p

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1059 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Nat → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ ec73929_6895_1_954 B K H a p

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1060 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ ec73929_6895_1_961 B K H a p

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1062 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Nat → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ ec73929_6895_1_952 B K H a p

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1063 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Nat → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ ec73929_6895_1_957 B K H a p

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1064 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → Mul.{0} (@AddMonoidAlgebra.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_39 B K H a))) Nat ec73929_6895_1_18) (ec73929_6895_1_55 p)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ ec73929_6895_1_962 B K H a p

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1065 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Nat → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ ec73929_6895_1_964 B K H a p

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1066 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Nat → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ ec73929_6895_1_950 B K H a p

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1067 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Nat → Nat :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ ec73929_6895_1_959 B K H a p

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1069 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → NonUnitalNonAssocSemiring.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) → AddCommMonoid.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_981 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1070 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → NonUnitalNonAssocSemiring.{0} (@AddMonoidAlgebra.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) Nat ec73929_6895_1_18) (ec73929_6895_1_71 p ec_h0)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_989 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1071 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → Fact (Nat.Prime p) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1003 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1072 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → Fact (Nat.Prime p) → Int → OAI.NumberTheory.ABC.Witt.W.{0} p (ec73929_6895_1_39 B K H a) (ZMod p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_975 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1073 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → Nat → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_977 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1074 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_992 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1075 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → Fact (Nat.Prime p) → (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) → @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → OAI.NumberTheory.ABC.Witt.W.{0} p (ec73929_6895_1_39 B K H a) (ZMod p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_985 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1076 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → FunLike.{1, 1, 1} (@AlgHom.{0, 0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (ec73929_6895_1_59 p ec_h0) (ec73929_6895_1_155 B K H a p ec_h0) (ec73929_6895_1_151 B K H a p ec_h0) (ec73929_6895_1_181 B K H a p ec_h0) (ec73929_6895_1_178 B K H a p ec_h0)) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_996 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1078 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_982 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1080 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @Module.{0, 0} (ZMod p) (@AddMonoidAlgebra.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_39 B K H a))) Nat ec73929_6895_1_18) (ec73929_6895_1_71 p ec_h0)) (ec73929_6895_1_71 p ec_h0) (@AddMonoidAlgebra.instAddCommMonoid.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_39 B K H a))) Nat ec73929_6895_1_18) (ec73929_6895_1_71 p ec_h0)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_971 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1081 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → NonUnitalNonAssocSemiring.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_974 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1082 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_983 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1083 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_967 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1084 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @DistribMulAction.{0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@Semiring.toMonoid.{0} (ZMod p) (ec73929_6895_1_71 p ec_h0)) (@AddCommMonoid.toAddMonoid.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@Semiring.toAddCommMonoid.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (ec73929_6895_1_155 B K H a p ec_h0))) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_995 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1085 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → NonUnitalNonAssocSemiring.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1001 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1086 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @AlgHom.{0, 0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a) (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a) (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0))) (@AddMonoidAlgebra.semiring.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@Finsupp.instAddMonoid.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) Nat Nat.instAddMonoid)) (@AddMonoidAlgebra.semiring.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@Finsupp.instAddMonoid.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) Nat Nat.instAddMonoid)) (@AddMonoidAlgebra.algebra.{0, 0, 0} (ZMod p) (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0))) (@CommSemiring.toSemiring.{0} (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@Algebra.id.{0} (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@Finsupp.instAddMonoid.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) Nat Nat.instAddMonoid)) (@AddMonoidAlgebra.algebra.{0, 0, 0} (ZMod p) (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0))) (@CommSemiring.toSemiring.{0} (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@Algebra.id.{0} (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@Finsupp.instAddMonoid.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) Nat Nat.instAddMonoid)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_972 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1088 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → AddCommMonoid.{0} (@AddMonoidAlgebra.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) Nat ec73929_6895_1_18) (ec73929_6895_1_71 p ec_h0)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_987 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1089 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @Module.{0, 0} (ZMod p) (@AddMonoidAlgebra.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) Nat ec73929_6895_1_18) (ec73929_6895_1_71 p ec_h0)) (ec73929_6895_1_71 p ec_h0) (@AddMonoidAlgebra.instAddCommMonoid.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) Nat ec73929_6895_1_18) (ec73929_6895_1_71 p ec_h0)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_984 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1090 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_976 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1091 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_991 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1092 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → Mul.{0} (@AddMonoidAlgebra.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) Nat ec73929_6895_1_18) (ec73929_6895_1_71 p ec_h0)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1002 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1093 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1000 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1094 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_999 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1095 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → Semiring.{0} (@AddMonoidAlgebra.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) Nat ec73929_6895_1_18) (ec73929_6895_1_71 p ec_h0)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_990 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1098 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @DistribMulAction.{0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@Semiring.toMonoid.{0} (ZMod p) (ec73929_6895_1_71 p ec_h0)) (@AddCommMonoid.toAddMonoid.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@Semiring.toAddCommMonoid.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (ec73929_6895_1_151 B K H a p ec_h0))) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_980 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1099 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → Fact (Nat.Prime p) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_969 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1100 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → NonUnitalNonAssocSemiring.{0} (@AddMonoidAlgebra.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_39 B K H a))) Nat ec73929_6895_1_18) (ec73929_6895_1_71 p ec_h0)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_970 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1101 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_998 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1102 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_978 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1103 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → {p_1 : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → Prop} → (@Exists.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) fun (x : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) ↦ p_1 x) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ @ec73929_6895_1_994 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1104 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → Add.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_993 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1105 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → Fact (Nat.Prime p) → (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int) → Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → OAI.NumberTheory.ABC.Witt.W.{0} p (ec73929_6895_1_39 B K H a) (ZMod p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_973 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1106 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @Algebra.{0, 0} Int (@AddMonoidAlgebra.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) Nat ec73929_6895_1_18) (ec73929_6895_1_71 p ec_h0)) Int.instCommSemiring (@AddMonoidAlgebra.semiring.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) Nat ec73929_6895_1_18) (ec73929_6895_1_71 p ec_h0) (ec73929_6895_1_135 B K H a)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_988 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1107 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0) → ZMod p :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (V : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0)) ↦ ec73929_6895_1_1013 B K H a p ec_h0 V

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1108 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (W' : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0)) ↦ ec73929_6895_1_1009 B K H a p ec_h0 W'

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1109 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (W' : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0)) ↦ ec73929_6895_1_1010 B K H a p ec_h0 W'

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1110 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (W' : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0)) ↦ ec73929_6895_1_1012 B K H a p ec_h0 W'

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1111 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0) → ZMod p → ZMod p :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (V : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0)) ↦ ec73929_6895_1_1008 B K H a p ec_h0 V

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1112 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (W' : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0)) ↦ ec73929_6895_1_1017 B K H a p ec_h0 W'

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1113 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → Fact (Nat.Prime p) → (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) → @AlgHom.{0, 0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p)) (@AddMonoidAlgebra.semiring.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@Finsupp.instAddMonoid.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) Nat Nat.instAddMonoid)) (@CommSemiring.toSemiring.{0} (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@AddMonoidAlgebra.algebra.{0, 0, 0} (ZMod p) (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p)) (@CommSemiring.toSemiring.{0} (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@Algebra.id.{0} (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@Finsupp.instAddMonoid.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) Nat Nat.instAddMonoid)) (ec73929_6895_1_54 p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (x₀ : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) ↦ ec73929_6895_1_1004 B K H a p ec_h0 x₀

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1114 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (W' : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0)) ↦ ec73929_6895_1_1006 B K H a p ec_h0 W'

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1115 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → Fact (Nat.Prime p) → (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) → ZMod p :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (x₀ : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) ↦ ec73929_6895_1_1016 B K H a p ec_h0 x₀

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1116 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (W' : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0)) ↦ ec73929_6895_1_1015 B K H a p ec_h0 W'

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1117 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (W' : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0)) ↦ ec73929_6895_1_1011 B K H a p ec_h0 W'

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1118 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (V : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0)) ↦ ec73929_6895_1_1007 B K H a p ec_h0 V

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1119 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → Fact (Nat.Prime p) → (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) → ZMod p :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (x₀ : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) ↦ ec73929_6895_1_1014 B K H a p ec_h0 x₀

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1120 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (V : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0)) ↦ ec73929_6895_1_1005 B K H a p ec_h0 V

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1121 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0) → ZMod p :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (x₀ : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) (V : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0)) ↦ ec73929_6895_1_1019 B K H a p ec_h0 x₀ V

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1122 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → Fact (Nat.Prime p) → (I : Type) → Fintype.{0} I → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_247 B K H a) (ZMod p) (ec73929_6895_1_35 p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_247 B K H a) (ZMod p) (ec73929_6895_1_35 p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (I : Type) (fin : Fintype.{0} I) ↦ ec73929_6895_1_1020 B K H a p ec_h0 I fin

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1123 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → (I : Type) → Fintype.{0} I → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_247 B K H a) (ZMod p) (ec73929_6895_1_235 p ec_h0)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_247 B K H a) (ZMod p) (ec73929_6895_1_235 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (I : Type) (fin : Fintype.{0} I) ↦ ec73929_6895_1_1022 B K H a p ec_h0 I fin

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1124 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → (I : Type) → Fintype.{0} I → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_247 B K H a) (ZMod p) (ec73929_6895_1_235 p ec_h0)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_247 B K H a) (ZMod p) (ec73929_6895_1_235 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (I : Type) (fin : Fintype.{0} I) ↦ ec73929_6895_1_1021 B K H a p ec_h0 I fin

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1125 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0) → ZMod p → ZMod p :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (x₀ : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) (V : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0)) ↦ ec73929_6895_1_1018 B K H a p ec_h0 x₀ V

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1126 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → (I : Type) → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) → I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (I : Type) (M : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) (Y : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) ↦ ec73929_6895_1_1023 B K H a p ec_h0 I M Y

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1127 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → (I : Type) → Fintype.{0} I → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_247 B K H a) (ZMod p) (ec73929_6895_1_235 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (I : Type) (fin : Fintype.{0} I) (M : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) (Y : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) ↦ ec73929_6895_1_1025 B K H a p ec_h0 I fin M Y

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1128 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → (I : Type) → Fintype.{0} I → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_247 B K H a) (ZMod p) (ec73929_6895_1_235 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (I : Type) (fin : Fintype.{0} I) (M : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) (Y : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) ↦ ec73929_6895_1_1026 B K H a p ec_h0 I fin M Y

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1129 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → (I : Type) → Fintype.{0} I → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (I : Type) (fin : Fintype.{0} I) (M : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) (Y : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) ↦ ec73929_6895_1_1024 B K H a p ec_h0 I fin M Y

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1130 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → (I : Type) → Fintype.{0} I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0) → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (I : Type) (fin : Fintype.{0} I) (W' : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0)) (M : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) (Y : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) ↦ ec73929_6895_1_1027 B K H a p ec_h0 I fin W' M Y

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1131 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → (I : Type) → Fintype.{0} I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0) → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (I : Type) (fin : Fintype.{0} I) (W' : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0)) (M : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) (Y : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) ↦ ec73929_6895_1_1029 B K H a p ec_h0 I fin W' M Y

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1132 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → (I : Type) → Fintype.{0} I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0) → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (I : Type) (fin : Fintype.{0} I) (W' : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0)) (M : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) (Y : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) ↦ ec73929_6895_1_1028 B K H a p ec_h0 I fin W' M Y

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1145 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_6895_1_1043 B K H a

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1146 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_6895_1_1051 B K H a

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1147 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Nat :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_6895_1_1046 B K H a

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1148 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_6895_1_1042 B K H a

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1149 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) → Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_6895_1_1049 B K H a

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1151 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → {σ : Type} → Nat → Prod.{0, 0} σ (Fin (ec73929_6895_1_39 B K H a)) → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ @ec73929_6895_1_1047 B K H a

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1152 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_6895_1_1048 B K H a

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1154 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → @MvPolynomial.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) Int Int.instCommSemiring :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_6895_1_1050 B K H a

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1158 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → FunLike.{1, 1, 1} (@AlgHom.{0, 0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p)) (ZMod p) (ec73929_6895_1_35 p) (ec73929_6895_1_143 B K H a p) (ec73929_6895_1_55 p) (ec73929_6895_1_166 B K H a p) (ec73929_6895_1_54 p)) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p)) (ZMod p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ ec73929_6895_1_1054 B K H a p

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1160 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Nat → Nat :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ ec73929_6895_1_1055 B K H a p

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1161 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Nat → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ ec73929_6895_1_1062 B K H a p

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1162 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ ec73929_6895_1_1060 B K H a p

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1164 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → Add.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ ec73929_6895_1_1057 B K H a p

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1165 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Nat → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ ec73929_6895_1_1059 B K H a p

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1166 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → Mul.{0} (@AddMonoidAlgebra.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_39 B K H a))) Nat ec73929_6895_1_18) (ec73929_6895_1_55 p)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ ec73929_6895_1_1064 B K H a p

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1167 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Nat → Nat :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ ec73929_6895_1_1067 B K H a p

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1168 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Nat → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ ec73929_6895_1_1063 B K H a p

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1169 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ ec73929_6895_1_1058 B K H a p

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1170 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Nat → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ ec73929_6895_1_1065 B K H a p

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1171 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Nat → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ ec73929_6895_1_1066 B K H a p

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1172 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1101 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1173 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → NonUnitalNonAssocSemiring.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) → AddCommMonoid.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1069 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1174 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @AlgHom.{0, 0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a) (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a) (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0))) (@AddMonoidAlgebra.semiring.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@Finsupp.instAddMonoid.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) Nat Nat.instAddMonoid)) (@AddMonoidAlgebra.semiring.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@Finsupp.instAddMonoid.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) Nat Nat.instAddMonoid)) (@AddMonoidAlgebra.algebra.{0, 0, 0} (ZMod p) (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0))) (@CommSemiring.toSemiring.{0} (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@Algebra.id.{0} (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@Finsupp.instAddMonoid.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) Nat Nat.instAddMonoid)) (@AddMonoidAlgebra.algebra.{0, 0, 0} (ZMod p) (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0))) (@CommSemiring.toSemiring.{0} (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@Algebra.id.{0} (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@Finsupp.instAddMonoid.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) Nat Nat.instAddMonoid)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1086 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1175 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1091 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1176 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → NonUnitalNonAssocSemiring.{0} (@AddMonoidAlgebra.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_39 B K H a))) Nat ec73929_6895_1_18) (ec73929_6895_1_71 p ec_h0)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1100 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1177 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → NonUnitalNonAssocSemiring.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1081 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1178 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1083 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1180 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → NonUnitalNonAssocSemiring.{0} (@AddMonoidAlgebra.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) Nat ec73929_6895_1_18) (ec73929_6895_1_71 p ec_h0)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1070 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1181 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1094 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1182 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → Fact (Nat.Prime p) → (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int) → Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → OAI.NumberTheory.ABC.Witt.W.{0} p (ec73929_6895_1_39 B K H a) (ZMod p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1105 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1184 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → Nat → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1073 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1185 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1090 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1186 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → Fact (Nat.Prime p) → Int → OAI.NumberTheory.ABC.Witt.W.{0} p (ec73929_6895_1_39 B K H a) (ZMod p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1072 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1187 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → Add.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1104 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1188 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1102 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1191 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @Module.{0, 0} (ZMod p) (@AddMonoidAlgebra.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_39 B K H a))) Nat ec73929_6895_1_18) (ec73929_6895_1_71 p ec_h0)) (ec73929_6895_1_71 p ec_h0) (@AddMonoidAlgebra.instAddCommMonoid.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_39 B K H a))) Nat ec73929_6895_1_18) (ec73929_6895_1_71 p ec_h0)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1080 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1192 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → Semiring.{0} (@AddMonoidAlgebra.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) Nat ec73929_6895_1_18) (ec73929_6895_1_71 p ec_h0)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1095 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1194 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → Fact (Nat.Prime p) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1071 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1195 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1074 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1196 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → Mul.{0} (@AddMonoidAlgebra.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) Nat ec73929_6895_1_18) (ec73929_6895_1_71 p ec_h0)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1092 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1197 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @Module.{0, 0} (ZMod p) (@AddMonoidAlgebra.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) Nat ec73929_6895_1_18) (ec73929_6895_1_71 p ec_h0)) (ec73929_6895_1_71 p ec_h0) (@AddMonoidAlgebra.instAddCommMonoid.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) Nat ec73929_6895_1_18) (ec73929_6895_1_71 p ec_h0)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1089 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1198 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1082 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1199 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @DistribMulAction.{0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@Semiring.toMonoid.{0} (ZMod p) (ec73929_6895_1_71 p ec_h0)) (@AddCommMonoid.toAddMonoid.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@Semiring.toAddCommMonoid.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (ec73929_6895_1_155 B K H a p ec_h0))) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1084 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1200 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @Algebra.{0, 0} Int (@AddMonoidAlgebra.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) Nat ec73929_6895_1_18) (ec73929_6895_1_71 p ec_h0)) Int.instCommSemiring (@AddMonoidAlgebra.semiring.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) Nat ec73929_6895_1_18) (ec73929_6895_1_71 p ec_h0) (ec73929_6895_1_135 B K H a)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1106 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1201 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → Fact (Nat.Prime p) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1099 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1202 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → FunLike.{1, 1, 1} (@AlgHom.{0, 0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (ec73929_6895_1_59 p ec_h0) (ec73929_6895_1_155 B K H a p ec_h0) (ec73929_6895_1_151 B K H a p ec_h0) (ec73929_6895_1_181 B K H a p ec_h0) (ec73929_6895_1_178 B K H a p ec_h0)) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1076 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1203 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → {p_1 : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → Prop} → (@Exists.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) fun (x : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) ↦ p_1 x) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ @ec73929_6895_1_1103 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1204 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1093 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1205 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → Fact (Nat.Prime p) → (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) → @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → OAI.NumberTheory.ABC.Witt.W.{0} p (ec73929_6895_1_39 B K H a) (ZMod p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1075 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1206 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1078 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1207 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → AddCommMonoid.{0} (@AddMonoidAlgebra.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) Nat ec73929_6895_1_18) (ec73929_6895_1_71 p ec_h0)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1088 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1208 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @DistribMulAction.{0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@Semiring.toMonoid.{0} (ZMod p) (ec73929_6895_1_71 p ec_h0)) (@AddCommMonoid.toAddMonoid.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@Semiring.toAddCommMonoid.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (ec73929_6895_1_151 B K H a p ec_h0))) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1098 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1209 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → NonUnitalNonAssocSemiring.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1085 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1210 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → Fact (Nat.Prime p) → (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) → ZMod p :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (x₀ : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) ↦ ec73929_6895_1_1115 B K H a p ec_h0 x₀

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1211 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (V : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0)) ↦ ec73929_6895_1_1120 B K H a p ec_h0 V

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1212 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → Fact (Nat.Prime p) → (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) → ZMod p :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (x₀ : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) ↦ ec73929_6895_1_1119 B K H a p ec_h0 x₀

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1213 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (W' : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0)) ↦ ec73929_6895_1_1108 B K H a p ec_h0 W'

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1214 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0) → ZMod p → ZMod p :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (V : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0)) ↦ ec73929_6895_1_1111 B K H a p ec_h0 V

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1215 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (W' : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0)) ↦ ec73929_6895_1_1114 B K H a p ec_h0 W'

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1216 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → Fact (Nat.Prime p) → (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) → @AlgHom.{0, 0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p)) (@AddMonoidAlgebra.semiring.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@Finsupp.instAddMonoid.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) Nat Nat.instAddMonoid)) (@CommSemiring.toSemiring.{0} (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@AddMonoidAlgebra.algebra.{0, 0, 0} (ZMod p) (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p)) (@CommSemiring.toSemiring.{0} (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@Algebra.id.{0} (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@Finsupp.instAddMonoid.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) Nat Nat.instAddMonoid)) (ec73929_6895_1_54 p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (x₀ : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) ↦ ec73929_6895_1_1113 B K H a p ec_h0 x₀

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1217 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (W' : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0)) ↦ ec73929_6895_1_1112 B K H a p ec_h0 W'

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1218 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (W' : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0)) ↦ ec73929_6895_1_1116 B K H a p ec_h0 W'

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1219 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (W' : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0)) ↦ ec73929_6895_1_1110 B K H a p ec_h0 W'

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1220 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (W' : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0)) ↦ ec73929_6895_1_1117 B K H a p ec_h0 W'

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1221 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (W' : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0)) ↦ ec73929_6895_1_1109 B K H a p ec_h0 W'

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1222 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (V : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0)) ↦ ec73929_6895_1_1118 B K H a p ec_h0 V

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1223 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0) → ZMod p :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (V : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0)) ↦ ec73929_6895_1_1107 B K H a p ec_h0 V

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1224 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → (I : Type) → Fintype.{0} I → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_247 B K H a) (ZMod p) (ec73929_6895_1_235 p ec_h0)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_247 B K H a) (ZMod p) (ec73929_6895_1_235 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (I : Type) (fin : Fintype.{0} I) ↦ ec73929_6895_1_1123 B K H a p ec_h0 I fin

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1225 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → Fact (Nat.Prime p) → (I : Type) → Fintype.{0} I → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_247 B K H a) (ZMod p) (ec73929_6895_1_35 p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_247 B K H a) (ZMod p) (ec73929_6895_1_35 p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (I : Type) (fin : Fintype.{0} I) ↦ ec73929_6895_1_1122 B K H a p ec_h0 I fin

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1226 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → (I : Type) → Fintype.{0} I → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_247 B K H a) (ZMod p) (ec73929_6895_1_235 p ec_h0)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_247 B K H a) (ZMod p) (ec73929_6895_1_235 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (I : Type) (fin : Fintype.{0} I) ↦ ec73929_6895_1_1124 B K H a p ec_h0 I fin

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1227 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0) → ZMod p :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (x₀ : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) (V : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0)) ↦ ec73929_6895_1_1121 B K H a p ec_h0 x₀ V

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1228 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0) → ZMod p → ZMod p :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (x₀ : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) (V : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0)) ↦ ec73929_6895_1_1125 B K H a p ec_h0 x₀ V

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1229 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → (I : Type) → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) → I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (I : Type) (M : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) (Y : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) ↦ ec73929_6895_1_1126 B K H a p ec_h0 I M Y

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1230 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → (I : Type) → Fintype.{0} I → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_247 B K H a) (ZMod p) (ec73929_6895_1_235 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (I : Type) (fin : Fintype.{0} I) (M : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) (Y : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) ↦ ec73929_6895_1_1127 B K H a p ec_h0 I fin M Y

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1231 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → (I : Type) → Fintype.{0} I → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (I : Type) (fin : Fintype.{0} I) (M : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) (Y : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) ↦ ec73929_6895_1_1129 B K H a p ec_h0 I fin M Y

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1232 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → (I : Type) → Fintype.{0} I → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_247 B K H a) (ZMod p) (ec73929_6895_1_235 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (I : Type) (fin : Fintype.{0} I) (M : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) (Y : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) ↦ ec73929_6895_1_1128 B K H a p ec_h0 I fin M Y

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1233 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → (I : Type) → Fintype.{0} I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0) → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (I : Type) (fin : Fintype.{0} I) (W' : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0)) (M : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) (Y : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) ↦ ec73929_6895_1_1131 B K H a p ec_h0 I fin W' M Y

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1234 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → (I : Type) → Fintype.{0} I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0) → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (I : Type) (fin : Fintype.{0} I) (W' : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0)) (M : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) (Y : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) ↦ ec73929_6895_1_1130 B K H a p ec_h0 I fin W' M Y

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1235 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → (I : Type) → Fintype.{0} I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0) → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (I : Type) (fin : Fintype.{0} I) (W' : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0)) (M : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) (Y : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) ↦ ec73929_6895_1_1132 B K H a p ec_h0 I fin W' M Y

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1248 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_6895_1_1145 B K H a

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1249 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → @MvPolynomial.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) Int Int.instCommSemiring :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_6895_1_1154 B K H a

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1250 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_6895_1_1152 B K H a

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1251 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_6895_1_1148 B K H a

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1252 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_6895_1_1146 B K H a

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1254 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → {σ : Type} → Nat → Prod.{0, 0} σ (Fin (ec73929_6895_1_39 B K H a)) → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ @ec73929_6895_1_1151 B K H a

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1256 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) → Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_6895_1_1149 B K H a

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1257 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Nat :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_6895_1_1147 B K H a

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1258 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Nat → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ ec73929_6895_1_1168 B K H a p

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1260 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → Add.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ ec73929_6895_1_1164 B K H a p

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1261 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Nat → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ ec73929_6895_1_1171 B K H a p

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1262 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → Mul.{0} (@AddMonoidAlgebra.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_39 B K H a))) Nat ec73929_6895_1_18) (ec73929_6895_1_55 p)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ ec73929_6895_1_1166 B K H a p

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1264 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Nat → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ ec73929_6895_1_1161 B K H a p

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1265 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Nat → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ ec73929_6895_1_1165 B K H a p

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1266 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Nat → Nat :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ ec73929_6895_1_1160 B K H a p

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1268 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Nat → Nat :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ ec73929_6895_1_1167 B K H a p

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1269 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → FunLike.{1, 1, 1} (@AlgHom.{0, 0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p)) (ZMod p) (ec73929_6895_1_35 p) (ec73929_6895_1_143 B K H a p) (ec73929_6895_1_55 p) (ec73929_6895_1_166 B K H a p) (ec73929_6895_1_54 p)) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p)) (ZMod p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ ec73929_6895_1_1158 B K H a p

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1271 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ ec73929_6895_1_1169 B K H a p

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1273 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Nat → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ ec73929_6895_1_1170 B K H a p

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1274 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ ec73929_6895_1_1162 B K H a p

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1275 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @Module.{0, 0} (ZMod p) (@AddMonoidAlgebra.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) Nat ec73929_6895_1_18) (ec73929_6895_1_71 p ec_h0)) (ec73929_6895_1_71 p ec_h0) (@AddMonoidAlgebra.instAddCommMonoid.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) Nat ec73929_6895_1_18) (ec73929_6895_1_71 p ec_h0)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1197 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1276 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1181 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1277 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → NonUnitalNonAssocSemiring.{0} (@AddMonoidAlgebra.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_39 B K H a))) Nat ec73929_6895_1_18) (ec73929_6895_1_71 p ec_h0)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1176 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1278 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @DistribMulAction.{0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@Semiring.toMonoid.{0} (ZMod p) (ec73929_6895_1_71 p ec_h0)) (@AddCommMonoid.toAddMonoid.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@Semiring.toAddCommMonoid.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (ec73929_6895_1_151 B K H a p ec_h0))) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1208 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1279 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → AddCommMonoid.{0} (@AddMonoidAlgebra.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) Nat ec73929_6895_1_18) (ec73929_6895_1_71 p ec_h0)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1207 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1280 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → Nat → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1184 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1281 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @Algebra.{0, 0} Int (@AddMonoidAlgebra.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) Nat ec73929_6895_1_18) (ec73929_6895_1_71 p ec_h0)) Int.instCommSemiring (@AddMonoidAlgebra.semiring.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) Nat ec73929_6895_1_18) (ec73929_6895_1_71 p ec_h0) (ec73929_6895_1_135 B K H a)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1200 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1282 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → {p_1 : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → Prop} → (@Exists.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) fun (x : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) ↦ p_1 x) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ @ec73929_6895_1_1203 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1283 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → FunLike.{1, 1, 1} (@AlgHom.{0, 0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (ec73929_6895_1_59 p ec_h0) (ec73929_6895_1_155 B K H a p ec_h0) (ec73929_6895_1_151 B K H a p ec_h0) (ec73929_6895_1_181 B K H a p ec_h0) (ec73929_6895_1_178 B K H a p ec_h0)) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1202 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1284 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1198 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1286 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → Fact (Nat.Prime p) → (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int) → Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → OAI.NumberTheory.ABC.Witt.W.{0} p (ec73929_6895_1_39 B K H a) (ZMod p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1182 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1287 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → Fact (Nat.Prime p) → (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) → @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → OAI.NumberTheory.ABC.Witt.W.{0} p (ec73929_6895_1_39 B K H a) (ZMod p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1205 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1290 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → NonUnitalNonAssocSemiring.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) → AddCommMonoid.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1173 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1291 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → Fact (Nat.Prime p) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1194 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1292 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1204 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1293 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @AlgHom.{0, 0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a) (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a) (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0))) (@AddMonoidAlgebra.semiring.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@Finsupp.instAddMonoid.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) Nat Nat.instAddMonoid)) (@AddMonoidAlgebra.semiring.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@Finsupp.instAddMonoid.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) Nat Nat.instAddMonoid)) (@AddMonoidAlgebra.algebra.{0, 0, 0} (ZMod p) (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0))) (@CommSemiring.toSemiring.{0} (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@Algebra.id.{0} (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@Finsupp.instAddMonoid.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) Nat Nat.instAddMonoid)) (@AddMonoidAlgebra.algebra.{0, 0, 0} (ZMod p) (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0))) (@CommSemiring.toSemiring.{0} (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@Algebra.id.{0} (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@Finsupp.instAddMonoid.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) Nat Nat.instAddMonoid)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1174 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1294 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → NonUnitalNonAssocSemiring.{0} (@AddMonoidAlgebra.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) Nat ec73929_6895_1_18) (ec73929_6895_1_71 p ec_h0)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1180 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1295 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @Module.{0, 0} (ZMod p) (@AddMonoidAlgebra.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_39 B K H a))) Nat ec73929_6895_1_18) (ec73929_6895_1_71 p ec_h0)) (ec73929_6895_1_71 p ec_h0) (@AddMonoidAlgebra.instAddCommMonoid.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_39 B K H a))) Nat ec73929_6895_1_18) (ec73929_6895_1_71 p ec_h0)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1191 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1296 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → NonUnitalNonAssocSemiring.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1177 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1297 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1178 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1298 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → Semiring.{0} (@AddMonoidAlgebra.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) Nat ec73929_6895_1_18) (ec73929_6895_1_71 p ec_h0)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1192 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1299 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → Mul.{0} (@AddMonoidAlgebra.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) Nat ec73929_6895_1_18) (ec73929_6895_1_71 p ec_h0)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1196 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1300 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → Add.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1187 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1301 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → Fact (Nat.Prime p) → Int → OAI.NumberTheory.ABC.Witt.W.{0} p (ec73929_6895_1_39 B K H a) (ZMod p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1186 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1303 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1195 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1304 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1172 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1305 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1185 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1306 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → NonUnitalNonAssocSemiring.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1209 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1307 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1188 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1308 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → Fact (Nat.Prime p) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1201 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1309 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1206 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1310 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1175 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1311 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @DistribMulAction.{0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@Semiring.toMonoid.{0} (ZMod p) (ec73929_6895_1_71 p ec_h0)) (@AddCommMonoid.toAddMonoid.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@Semiring.toAddCommMonoid.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (ec73929_6895_1_155 B K H a p ec_h0))) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1199 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1313 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (W' : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0)) ↦ ec73929_6895_1_1218 B K H a p ec_h0 W'

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1314 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (V : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0)) ↦ ec73929_6895_1_1211 B K H a p ec_h0 V

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1315 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0) → ZMod p → ZMod p :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (V : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0)) ↦ ec73929_6895_1_1214 B K H a p ec_h0 V

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1316 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (W' : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0)) ↦ ec73929_6895_1_1220 B K H a p ec_h0 W'

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1317 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (W' : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0)) ↦ ec73929_6895_1_1213 B K H a p ec_h0 W'

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1318 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → Fact (Nat.Prime p) → (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) → @AlgHom.{0, 0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p)) (@AddMonoidAlgebra.semiring.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@Finsupp.instAddMonoid.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) Nat Nat.instAddMonoid)) (@CommSemiring.toSemiring.{0} (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@AddMonoidAlgebra.algebra.{0, 0, 0} (ZMod p) (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p)) (@CommSemiring.toSemiring.{0} (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@Algebra.id.{0} (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@Finsupp.instAddMonoid.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) Nat Nat.instAddMonoid)) (ec73929_6895_1_54 p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (x₀ : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) ↦ ec73929_6895_1_1216 B K H a p ec_h0 x₀

end Augmented

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing
end
end


