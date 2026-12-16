-- Prove2me | Definitions.hex_6b.hex_c9.Def_OAIQ844VE268
-- name    : OAIQ844VE268
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T19:19:44.364476+00:00
-- url     : https://prove2.me/theorems/6bc9b25b-21c9-5668-b9e1-8fb07248703b
-- title:
--   Definitions bundle OAIQ844VE268 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 485 declarations of OpenAI's Lean: 466 definitions and 19 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_1004`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_1012`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_1016`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_1029`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_1032`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_1034`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_1050`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_1051`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_1056`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_1059`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_1060`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_1068`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_1069`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_1070`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_1071`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_1072`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_1073`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_1074`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_1075`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_1083`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_1094`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_1112`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_1114`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_1119`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_1120`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_1121`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_1126`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_1141`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_1142`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_1143`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_1144`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_1151`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_1152`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_1154`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_1156`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_1160`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_1161`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_1162`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_1163`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_1164` and 426 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_GluingCorrection`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/GluingCorrection.lean), [`EffectiveVojta_Obstruction_CongruentLabels`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/CongruentLabels.lean), [`EffectiveVojta_Obstruction_ProbeBounds`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/ProbeBounds.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE248`, `OAIQ844VE251`, `OAIQ844VE252`, `OAIQ844VE253` and `OAIQ844VE254` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE277`, `OAIQ844VE278`, `OAIQ844VE279`, `OAIQ844VE281`, `OAIQ844VE282`, `OAIQ844VE284` and `OAIQ844VE285`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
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
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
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
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.ClassNumber.AdmissibleAbs
import Mathlib.NumberTheory.ClassNumber.Finite
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.ProperSpace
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
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.WittVector.Identities
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_26.hex_85.Def_OAIQ844VE248
import Definitions.hex_ab.hex_46.Def_OAIQ844VE251
import Definitions.hex_b2.hex_9d.Def_OAIQ844VE252
import Definitions.hex_68.hex_dc.Def_OAIQ844VE253
import Definitions.hex_61.hex_26.Def_OAIQ844VE254

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_GluingCorrection
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0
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

omit g [Fact p.Prime] in
theorem ec73929_5836_1_507 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) {a₁ a₂ : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0)} (f : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0) → Prop), @Eq.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0)) a₁ a₂ → @Eq.{1} Prop (f a₁) (f a₂) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ @ec73929_5836_1_187 B K H a p ec_h0

omit g [Fact p.Prime] in
theorem ec73929_5836_1_566 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) {D E D' E' : Real} {f g : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) (ec73929_5836_1_66 B K H a) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))}, @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_5836_1_66 B K H a) p (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) D E f → @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_5836_1_66 B K H a) p (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) D' E' g → @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_5836_1_66 B K H a) p (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) D D') (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) E E') (@HMul.hMul.{0, 0, 0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) (ec73929_5836_1_66 B K H a) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) (ec73929_5836_1_66 B K H a) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) (ec73929_5836_1_66 B K H a) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@instHMul.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) (ec73929_5836_1_66 B K H a) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@AddMonoidAlgebra.instMul.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) (Fin (ec73929_5836_1_66 B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@Finsupp.instAdd.{0, 0} (Prod.{0, 0} (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) (Fin (ec73929_5836_1_66 B K H a))) Nat (@AddMonoid.toAddZeroClass.{0} Nat Nat.instAddMonoid)))) f g) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ @ec73929_5836_1_499 B K H a p

omit g [Fact p.Prime] in
theorem ec73929_5836_1_567 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) {p_1 : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0) → Prop} (w : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0)), p_1 w → @Exists.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0)) p_1 :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ @ec73929_5836_1_508 B K H a p ec_h0

omit g [Fact p.Prime] in
theorem ec73929_5836_1_569 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) {a₁ a₂ : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0)} (f : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0) → Prop), @Eq.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0)) a₁ a₂ → @Eq.{1} Prop (f a₁) (f a₂) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ @ec73929_5836_1_507 B K H a p ec_h0

/-! ## Correcting -/

end Augmented

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_CongruentLabels
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Choosing helpers

Construction of the fixed inputs for the obstruction. The helpers are chosen only once:
there is no dependence here on the probe degree parameter or on the auxiliary Witt prime.
-/

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement

open Real (exp log)

variable (g : JetAgreement)

theorem ec56481_2270_1_198 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec56481_2270_1_93 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ (ec56481_2270_1_117 g).1 (ec56481_2270_1_89 g).1 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height_pos g)

theorem ec56481_2270_1_199 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec56481_2270_1_94 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_196 g (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height_pos g)

theorem ec56481_2270_1_474 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_331 g) (Nat.add ec56481_2270_1_177 ec56481_2270_1_250) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_473 g ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false (ec56481_2270_1_193 g) (ec56481_2270_1_139 g) Bool.false (nat_lit 6) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec56481_2270_1_63 (ec56481_2270_1_139 g) Bool.false (nat_lit 6) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 6))) (@Eq.refl.{1} Bool Bool.true)).1 (ec56481_2270_1_199 g))

theorem ec56481_2270_1_480 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_331 g) (Nat.mul (Nat.succ (nat_lit 12799)) ec56481_2270_1_268) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_340 g ec56481_2270_1_268 Bool.false (nat_lit 12799) (ec56481_2270_1_474 g)

theorem ec56481_2270_1_510 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_331 g) (Nat.add ec56481_2270_1_168 ec56481_2270_1_239) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_509 g (ec56481_2270_1_143 g (ec56481_2270_1_199 g))

theorem ec56481_2270_1_512 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_331 g) (Nat.mul (Nat.succ (nat_lit 12799)) ec56481_2270_1_262) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_340 g ec56481_2270_1_262 Bool.false (nat_lit 12799) (ec56481_2270_1_510 g)

theorem ec56481_2270_1_515 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_331 g) ec56481_2270_1_269 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_331 g) (Nat.add ec56481_2270_1_264 ec56481_2270_1_269) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_338 g ec56481_2270_1_264 ec56481_2270_1_269 Bool.false Bool.false (ec56481_2270_1_512 g)

theorem ec56481_2270_1_526 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_331 g) (Nat.add ec56481_2270_1_220 ec56481_2270_1_141) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_525 g ((ec56481_2270_1_117 g).2.2.2.2.2.2.2.2.2.2.1 (ec56481_2270_1_198 g))

theorem ec56481_2270_1_527 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_331 g) (Nat.mul (Nat.succ (nat_lit 12799)) ec56481_2270_1_257) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_340 g ec56481_2270_1_257 Bool.false (nat_lit 12799) (ec56481_2270_1_526 g)

theorem ec56481_2270_1_536 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_331 g) (Nat.add ec56481_2270_1_264 ec56481_2270_1_269) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_515 g (ec56481_2270_1_480 g)

theorem ec56481_2270_1_560 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), Not (@LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec56481_2270_1_193 g) (ec56481_2270_1_136 g)) → False :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (h : Not (@LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec56481_2270_1_193 g) (ec56481_2270_1_136 g))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 512000021226800) ec56481_2270_1_86 (ec56481_2270_1_326 g) (Nat.add ec56481_2270_1_324 ec56481_2270_1_342) (ec56481_2270_1_552 g (ec56481_2270_1_546 g (ec56481_2270_1_338 g ec56481_2270_1_285 ec56481_2270_1_292 Bool.true Bool.false (ec56481_2270_1_338 g ec56481_2270_1_245 ec56481_2270_1_258 Bool.true Bool.false (ec56481_2270_1_340 g ec56481_2270_1_238 Bool.true (nat_lit 12799) (ec56481_2270_1_464 g (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.false (ec56481_2270_1_136 g) (ec56481_2270_1_193 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec56481_2270_1_193 g) (ec56481_2270_1_136 g) h) (ec56481_2270_1_198 g)))) (ec56481_2270_1_527 g)) (ec56481_2270_1_536 g)))) (@Eq.refl.{1} Bool Bool.true)

theorem ec56481_2270_1_561 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec56481_2270_1_193 g) (ec56481_2270_1_136 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @Classical.byContradiction (@LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec56481_2270_1_193 g) (ec56481_2270_1_136 g)) (ec56481_2270_1_560 g)

theorem ec56481_2270_1_562 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (f : Fin (ec56481_2270_1_6 g) → Nat), (∀ (i : Fin (ec56481_2270_1_6 g)), And (Nat.Prime (f i)) (And (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (Real.log (ec56481_2270_1_4 (f i)))) (ec56481_2270_1_5 (Real.log (ec56481_2270_1_4 (f i))) (ec56481_2270_1_193 g))))) → ∀ (i : Fin (ec56481_2270_1_6 g)), @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (Real.log (ec56481_2270_1_4 (f i))) (ec56481_2270_1_136 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (f : Fin (ec56481_2270_1_6 g) → Nat) (hf : ∀ (i : Fin (ec56481_2270_1_6 g)), And (Nat.Prime (f i)) (And (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (Real.log (ec56481_2270_1_4 (f i)))) (ec56481_2270_1_5 (Real.log (ec56481_2270_1_4 (f i))) (ec56481_2270_1_193 g))))) (i : Fin (ec56481_2270_1_6 g)) ↦ @LE.le.trans.{0} Real Real.instPreorder (Real.log (ec56481_2270_1_4 (f i))) (ec56481_2270_1_193 g) (ec56481_2270_1_136 g) (@And.right (ec56481_2270_1_151 g (Real.log (ec56481_2270_1_4 (f i)))) (ec56481_2270_1_5 (Real.log (ec56481_2270_1_4 (f i))) (ec56481_2270_1_193 g)) (@And.right (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (Real.log (ec56481_2270_1_4 (f i)))) (ec56481_2270_1_5 (Real.log (ec56481_2270_1_4 (f i))) (ec56481_2270_1_193 g))) (@And.right (Nat.Prime (f i)) (And (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (Real.log (ec56481_2270_1_4 (f i)))) (ec56481_2270_1_5 (Real.log (ec56481_2270_1_4 (f i))) (ec56481_2270_1_193 g)))) (hf i)))) (ec56481_2270_1_561 g)

theorem ec56481_2270_1_598 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (f : Fin (ec56481_2270_1_6 g) → Nat), And (ec56481_2270_1_34 g f) (∀ (i : Fin (ec56481_2270_1_6 g)), And (Nat.Prime (f i)) (And (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (Real.log (ec56481_2270_1_4 (f i)))) (ec56481_2270_1_5 (Real.log (ec56481_2270_1_4 (f i))) (ec56481_2270_1_193 g))))) → Nonempty.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (f : Fin (ec56481_2270_1_6 g) → Nat) (h : And (ec56481_2270_1_34 g f) (∀ (i : Fin (ec56481_2270_1_6 g)), And (Nat.Prime (f i)) (And (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (Real.log (ec56481_2270_1_4 (f i)))) (ec56481_2270_1_5 (Real.log (ec56481_2270_1_4 (f i))) (ec56481_2270_1_193 g)))))) ↦ @And.casesOn.{0} (ec56481_2270_1_34 g f) (∀ (i : Fin (ec56481_2270_1_6 g)), And (Nat.Prime (f i)) (And (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (Real.log (ec56481_2270_1_4 (f i)))) (ec56481_2270_1_5 (Real.log (ec56481_2270_1_4 (f i))) (ec56481_2270_1_193 g))))) (fun (x : And (ec56481_2270_1_34 g f) (∀ (i : Fin (ec56481_2270_1_6 g)), And (Nat.Prime (f i)) (And (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (Real.log (ec56481_2270_1_4 (f i)))) (ec56481_2270_1_5 (Real.log (ec56481_2270_1_4 (f i))) (ec56481_2270_1_193 g)))))) ↦ Nonempty.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g)) h fun (inj : ec56481_2270_1_34 g f) (hf : ∀ (i : Fin (ec56481_2270_1_6 g)), And (Nat.Prime (f i)) (And (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g
    (Real.log (ec56481_2270_1_4 (f i)))) (ec56481_2270_1_5 (Real.log (ec56481_2270_1_4 (f i))) (ec56481_2270_1_193 g))))) ↦ @Nonempty.intro.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (@OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.mk g (ec56481_2270_1_232 g) f (fun (i : Fin (ec56481_2270_1_6 g)) ↦ @And.left (Nat.Prime (f i)) (And (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_563 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_563 g f i) (ec56481_2270_1_193 g)))) (hf i)) inj (fun (i : Fin (ec56481_2270_1_6 g)) ↦ @And.left (ec56481_2270_1_151 g (ec56481_2270_1_564 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_564 g f i) (ec56481_2270_1_193 g)) (@And.right (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_564 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_564 g f i) (ec56481_2270_1_193 g))) (@And.right (Nat.Prime (f i)) (And (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_564 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_564 g f i) (ec56481_2270_1_193 g)))) (hf i)))) (ec56481_2270_1_562 g f hf) (fun (i : Fin (ec56481_2270_1_6 g)) ↦ @ec56481_2270_1_19 g (ec56481_2270_1_28 g i (ec56481_2270_1_232 g)) (ec56481_2270_1_22 g i (ec56481_2270_1_232 g))
    (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.z₀ g) (@Classical.choose.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (fun (z : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) ↦ And (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.label g z) (And (∀ (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), ec56481_2270_1_10 (ec56481_2270_1_50 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g)) (ec56481_2270_1_40 (z t) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.z₀ g t))) (∀ (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), ec56481_2270_1_5 (ec56481_2270_1_15 (ec56481_2270_1_12 (z t))) (ec56481_2270_1_144 g)))) (@OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.helper g (f i) (@And.left (Nat.Prime (f i)) (And (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_596 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_596 g f i) (ec56481_2270_1_193 g)))) (hf i)) (@And.left (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_596 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_596 g f i) (ec56481_2270_1_193 g))) (@And.right (Nat.Prime (f i)) (And (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g)))
    (And (ec56481_2270_1_151 g (ec56481_2270_1_596 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_596 g f i) (ec56481_2270_1_193 g)))) (hf i))) (ec56481_2270_1_562 g f hf i)))) (fun (i : Fin (ec56481_2270_1_6 g)) ↦ @Decidable.casesOn.{0} (ec56481_2270_1_28 g i (ec56481_2270_1_232 g)) (fun (x : Decidable (ec56481_2270_1_28 g i (ec56481_2270_1_232 g))) ↦ OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.label g (ec56481_2270_1_566 g (fun (i : Fin (ec56481_2270_1_6 g)) ↦ @Classical.choose.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (fun (z : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) ↦ And (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.label g z) (And (∀ (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), ec56481_2270_1_10 (ec56481_2270_1_50 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g)) (ec56481_2270_1_40 (z t) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.z₀ g t))) (∀ (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), ec56481_2270_1_5 (ec56481_2270_1_15 (ec56481_2270_1_12 (z t))) (ec56481_2270_1_144 g)))) (@OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.helper g (f i) (@And.left (Nat.Prime (f i)) (And (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_596 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_596 g f i) (ec56481_2270_1_193 g))))
    (hf i)) (@And.left (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_596 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_596 g f i) (ec56481_2270_1_193 g))) (@And.right (Nat.Prime (f i)) (And (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_596 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_596 g f i) (ec56481_2270_1_193 g)))) (hf i))) (ec56481_2270_1_562 g f hf i))) i)) (ec56481_2270_1_565 g i) (fun (h : Not (ec56481_2270_1_28 g i (ec56481_2270_1_232 g))) ↦ @ec56481_2270_1_567 g (fun (i : Fin (ec56481_2270_1_6 g)) ↦ @Classical.choose.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (fun (z : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) ↦ And (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.label g z) (And (∀ (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), ec56481_2270_1_10 (ec56481_2270_1_50 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g)) (ec56481_2270_1_40 (z t) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.z₀ g t))) (∀ (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), ec56481_2270_1_5 (ec56481_2270_1_15 (ec56481_2270_1_12 (z t))) (ec56481_2270_1_144 g)))) (@OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.helper g (f i) (@And.left
    (Nat.Prime (f i)) (And (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_596 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_596 g f i) (ec56481_2270_1_193 g)))) (hf i)) (@And.left (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_596 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_596 g f i) (ec56481_2270_1_193 g))) (@And.right (Nat.Prime (f i)) (And (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_596 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_596 g f i) (ec56481_2270_1_193 g)))) (hf i))) (ec56481_2270_1_562 g f hf i))) i (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.label g (@Classical.choose.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (fun (z : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) ↦ And (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.label g z) (And (∀ (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), ec56481_2270_1_10 (ec56481_2270_1_50 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g)) (ec56481_2270_1_40 (z t) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.z₀ g t))) (∀ (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), ec56481_2270_1_5
    (ec56481_2270_1_15 (ec56481_2270_1_12 (z t))) (ec56481_2270_1_144 g)))) (@OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.helper g (f i) (@And.left (Nat.Prime (f i)) (And (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_596 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_596 g f i) (ec56481_2270_1_193 g)))) (hf i)) (@And.left (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_596 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_596 g f i) (ec56481_2270_1_193 g))) (@And.right (Nat.Prime (f i)) (And (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_596 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_596 g f i) (ec56481_2270_1_193 g)))) (hf i))) (ec56481_2270_1_562 g f hf i)))) (@id.{0} (ec56481_2270_1_568 g (fun (i : Fin (ec56481_2270_1_6 g)) ↦ @Classical.choose.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (fun (z : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) ↦ And (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.label g z) (And (∀ (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), ec56481_2270_1_10 (ec56481_2270_1_50 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))
    (ec56481_2270_1_40 (z t) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.z₀ g t))) (∀ (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), ec56481_2270_1_5 (ec56481_2270_1_15 (ec56481_2270_1_12 (z t))) (ec56481_2270_1_144 g)))) (@OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.helper g (f i) (@And.left (Nat.Prime (f i)) (And (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_596 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_596 g f i) (ec56481_2270_1_193 g)))) (hf i)) (@And.left (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_596 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_596 g f i) (ec56481_2270_1_193 g))) (@And.right (Nat.Prime (f i)) (And (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_596 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_596 g f i) (ec56481_2270_1_193 g)))) (hf i))) (ec56481_2270_1_562 g f hf i))) i (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.label g (@Classical.choose.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (fun (z : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) ↦ And (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.label g z) (And (∀ (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), ec56481_2270_1_10
    (ec56481_2270_1_50 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g)) (ec56481_2270_1_40 (z t) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.z₀ g t))) (∀ (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), ec56481_2270_1_5 (ec56481_2270_1_15 (ec56481_2270_1_12 (z t))) (ec56481_2270_1_144 g)))) (@OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.helper g (f i) (@And.left (Nat.Prime (f i)) (And (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_596 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_596 g f i) (ec56481_2270_1_193 g)))) (hf i)) (@And.left (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_596 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_596 g f i) (ec56481_2270_1_193 g))) (@And.right (Nat.Prime (f i)) (And (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_596 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_596 g f i) (ec56481_2270_1_193 g)))) (hf i))) (ec56481_2270_1_562 g f hf i))))) (@ec56481_2270_1_569 g (fun (i : Fin (ec56481_2270_1_6 g)) ↦ @Classical.choose.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (fun (z : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) ↦ And
    (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.label g z) (And (∀ (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), ec56481_2270_1_10 (ec56481_2270_1_50 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g)) (ec56481_2270_1_40 (z t) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.z₀ g t))) (∀ (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), ec56481_2270_1_5 (ec56481_2270_1_15 (ec56481_2270_1_12 (z t))) (ec56481_2270_1_144 g)))) (@OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.helper g (f i) (@And.left (Nat.Prime (f i)) (And (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_596 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_596 g f i) (ec56481_2270_1_193 g)))) (hf i)) (@And.left (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_596 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_596 g f i) (ec56481_2270_1_193 g))) (@And.right (Nat.Prime (f i)) (And (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_596 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_596 g f i) (ec56481_2270_1_193 g)))) (hf i))) (ec56481_2270_1_562 g f hf i))) i (@Classical.choose.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int)
    (fun (z : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) ↦ And (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.label g z) (And (∀ (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), ec56481_2270_1_10 (ec56481_2270_1_50 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g)) (ec56481_2270_1_40 (z t) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.z₀ g t))) (∀ (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), ec56481_2270_1_5 (ec56481_2270_1_15 (ec56481_2270_1_12 (z t))) (ec56481_2270_1_144 g)))) (@OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.helper g (f i) (@And.left (Nat.Prime (f i)) (And (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_596 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_596 g f i) (ec56481_2270_1_193 g)))) (hf i)) (@And.left (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_596 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_596 g f i) (ec56481_2270_1_193 g))) (@And.right (Nat.Prime (f i)) (And (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_596 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_596 g f i) (ec56481_2270_1_193 g)))) (hf i))) (ec56481_2270_1_562 g f hf i)))
    (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.label g) (@if_neg.{1} (ec56481_2270_1_28 g i (ec56481_2270_1_232 g)) (ec56481_2270_1_565 g i) h (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.z₀ g) (@Classical.choose.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (fun (z : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) ↦ And (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.label g z) (And (∀ (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), ec56481_2270_1_10 (ec56481_2270_1_50 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g)) (ec56481_2270_1_40 (z t) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.z₀ g t))) (∀ (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), ec56481_2270_1_5 (ec56481_2270_1_15 (ec56481_2270_1_12 (z t))) (ec56481_2270_1_144 g)))) (@OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.helper g (f i) (@And.left (Nat.Prime (f i)) (And (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_596 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_596 g f i) (ec56481_2270_1_193 g)))) (hf i)) (@And.left (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_596 g f i))
    (ec56481_2270_1_5 (ec56481_2270_1_596 g f i) (ec56481_2270_1_193 g))) (@And.right (Nat.Prime (f i)) (And (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_596 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_596 g f i) (ec56481_2270_1_193 g)))) (hf i))) (ec56481_2270_1_562 g f hf i)))))) (@And.left (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.label g (@Classical.choose.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (fun (z : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) ↦ And (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.label g z) (And (∀ (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), ec56481_2270_1_10 (ec56481_2270_1_50 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g)) (ec56481_2270_1_40 (z t) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.z₀ g t))) (∀ (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), ec56481_2270_1_5 (ec56481_2270_1_15 (ec56481_2270_1_12 (z t))) (ec56481_2270_1_144 g)))) (@OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.helper g (f i) (@And.left (Nat.Prime (f i)) (And (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_596 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_596 g f i) (ec56481_2270_1_193 g))))
    (hf i)) (@And.left (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_596 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_596 g f i) (ec56481_2270_1_193 g))) (@And.right (Nat.Prime (f i)) (And (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_596 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_596 g f i) (ec56481_2270_1_193 g)))) (hf i))) (ec56481_2270_1_562 g f hf i)))) (And (∀ (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), ec56481_2270_1_10 (ec56481_2270_1_50 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g)) (ec56481_2270_1_40 (@Classical.choose.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (fun (z : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) ↦ And (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.label g z) (And (∀ (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), ec56481_2270_1_10 (ec56481_2270_1_50 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g)) (ec56481_2270_1_40 (z t) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.z₀ g t))) (∀ (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), ec56481_2270_1_5 (ec56481_2270_1_15 (ec56481_2270_1_12 (z t))) (ec56481_2270_1_144 g)))) (@OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.helper g
    (f i) (@And.left (Nat.Prime (f i)) (And (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_596 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_596 g f i) (ec56481_2270_1_193 g)))) (hf i)) (@And.left (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_596 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_596 g f i) (ec56481_2270_1_193 g))) (@And.right (Nat.Prime (f i)) (And (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_596 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_596 g f i) (ec56481_2270_1_193 g)))) (hf i))) (ec56481_2270_1_562 g f hf i)) t) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.z₀ g t))) (∀ (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), ec56481_2270_1_5 (ec56481_2270_1_15 (ec56481_2270_1_12 (@Classical.choose.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (fun (z : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) ↦ And (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.label g z) (And (∀ (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), ec56481_2270_1_10 (ec56481_2270_1_50 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g)) (ec56481_2270_1_40
    (z t) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.z₀ g t))) (∀ (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), ec56481_2270_1_5 (ec56481_2270_1_15 (ec56481_2270_1_12 (z t))) (ec56481_2270_1_144 g)))) (@OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.helper g (f i) (@And.left (Nat.Prime (f i)) (And (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_596 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_596 g f i) (ec56481_2270_1_193 g)))) (hf i)) (@And.left (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_596 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_596 g f i) (ec56481_2270_1_193 g))) (@And.right (Nat.Prime (f i)) (And (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_596 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_596 g f i) (ec56481_2270_1_193 g)))) (hf i))) (ec56481_2270_1_562 g f hf i)) t))) (ec56481_2270_1_144 g))) (@Classical.choose_spec.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (fun (z : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) ↦ And (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.label g z) (And (∀ (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), ec56481_2270_1_10
    (ec56481_2270_1_50 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g)) (ec56481_2270_1_40 (z t) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.z₀ g t))) (∀ (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), ec56481_2270_1_5 (ec56481_2270_1_15 (ec56481_2270_1_12 (z t))) (ec56481_2270_1_144 g)))) (@OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.helper g (f i) (@And.left (Nat.Prime (f i)) (And (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_597 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_597 g f i) (ec56481_2270_1_193 g)))) (hf i)) (@And.left (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_597 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_597 g f i) (ec56481_2270_1_193 g))) (@And.right (Nat.Prime (f i)) (And (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_597 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_597 g f i) (ec56481_2270_1_193 g)))) (hf i))) (ec56481_2270_1_562 g f hf i))))) fun (h : ec56481_2270_1_28 g i (ec56481_2270_1_232 g)) ↦ @ec56481_2270_1_567 g (fun (i : Fin (ec56481_2270_1_6 g)) ↦ @Classical.choose.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (fun (z : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) ↦ And
    (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.label g z) (And (∀ (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), ec56481_2270_1_10 (ec56481_2270_1_50 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g)) (ec56481_2270_1_40 (z t) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.z₀ g t))) (∀ (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), ec56481_2270_1_5 (ec56481_2270_1_15 (ec56481_2270_1_12 (z t))) (ec56481_2270_1_144 g)))) (@OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.helper g (f i) (@And.left (Nat.Prime (f i)) (And (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_596 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_596 g f i) (ec56481_2270_1_193 g)))) (hf i)) (@And.left (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_596 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_596 g f i) (ec56481_2270_1_193 g))) (@And.right (Nat.Prime (f i)) (And (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_596 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_596 g f i) (ec56481_2270_1_193 g)))) (hf i))) (ec56481_2270_1_562 g f hf i))) i (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.label g
    (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.z₀ g)) (@id.{0} (ec56481_2270_1_568 g (fun (i : Fin (ec56481_2270_1_6 g)) ↦ @Classical.choose.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (fun (z : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) ↦ And (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.label g z) (And (∀ (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), ec56481_2270_1_10 (ec56481_2270_1_50 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g)) (ec56481_2270_1_40 (z t) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.z₀ g t))) (∀ (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), ec56481_2270_1_5 (ec56481_2270_1_15 (ec56481_2270_1_12 (z t))) (ec56481_2270_1_144 g)))) (@OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.helper g (f i) (@And.left (Nat.Prime (f i)) (And (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_596 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_596 g f i) (ec56481_2270_1_193 g)))) (hf i)) (@And.left (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_596 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_596 g f i) (ec56481_2270_1_193 g))) (@And.right (Nat.Prime (f i)) (And (Not (ec56481_2270_1_10 (ec56481_2270_1_8
    (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_596 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_596 g f i) (ec56481_2270_1_193 g)))) (hf i))) (ec56481_2270_1_562 g f hf i))) i (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.label g (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.z₀ g))) (@ec56481_2270_1_569 g (fun (i : Fin (ec56481_2270_1_6 g)) ↦ @Classical.choose.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (fun (z : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) ↦ And (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.label g z) (And (∀ (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), ec56481_2270_1_10 (ec56481_2270_1_50 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g)) (ec56481_2270_1_40 (z t) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.z₀ g t))) (∀ (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), ec56481_2270_1_5 (ec56481_2270_1_15 (ec56481_2270_1_12 (z t))) (ec56481_2270_1_144 g)))) (@OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.helper g (f i) (@And.left (Nat.Prime (f i)) (And (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_596 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_596 g f i) (ec56481_2270_1_193 g)))) (hf i)) (@And.left (Not
    (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_596 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_596 g f i) (ec56481_2270_1_193 g))) (@And.right (Nat.Prime (f i)) (And (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_596 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_596 g f i) (ec56481_2270_1_193 g)))) (hf i))) (ec56481_2270_1_562 g f hf i))) i (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.z₀ g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.label g) (@if_pos.{1} (ec56481_2270_1_28 g i (ec56481_2270_1_232 g)) (ec56481_2270_1_565 g i) h (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.z₀ g) (@Classical.choose.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (fun (z : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) ↦ And (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.label g z) (And (∀ (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), ec56481_2270_1_10 (ec56481_2270_1_50 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g)) (ec56481_2270_1_40 (z t) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.z₀ g t))) (∀ (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), ec56481_2270_1_5
    (ec56481_2270_1_15 (ec56481_2270_1_12 (z t))) (ec56481_2270_1_144 g)))) (@OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.helper g (f i) (@And.left (Nat.Prime (f i)) (And (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_596 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_596 g f i) (ec56481_2270_1_193 g)))) (hf i)) (@And.left (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_596 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_596 g f i) (ec56481_2270_1_193 g))) (@And.right (Nat.Prime (f i)) (And (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_596 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_596 g f i) (ec56481_2270_1_193 g)))) (hf i))) (ec56481_2270_1_562 g f hf i)))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.good g)) (@if_pos.{1} (ec56481_2270_1_28 g (ec56481_2270_1_232 g) (ec56481_2270_1_232 g)) (ec56481_2270_1_22 g (ec56481_2270_1_232 g) (ec56481_2270_1_232 g)) (@rfl.{1} (Fin (ec56481_2270_1_6 g)) (ec56481_2270_1_232 g)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.z₀ g) (@Classical.choose.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (fun
    (z : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) ↦ And (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.label g z) (And (∀ (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), ec56481_2270_1_10 (ec56481_2270_1_50 (ec56481_2270_1_8 (f (ec56481_2270_1_232 g))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g)) (ec56481_2270_1_40 (z t) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.z₀ g t))) (∀ (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), ec56481_2270_1_5 (ec56481_2270_1_15 (ec56481_2270_1_12 (z t))) (ec56481_2270_1_144 g)))) (@OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.helper g (f (ec56481_2270_1_232 g)) (@And.left (Nat.Prime (f (ec56481_2270_1_232 g))) (And (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f (ec56481_2270_1_232 g))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_596 g f (ec56481_2270_1_232 g))) (ec56481_2270_1_5 (ec56481_2270_1_596 g f (ec56481_2270_1_232 g)) (ec56481_2270_1_193 g)))) (hf (ec56481_2270_1_232 g))) (@And.left (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f (ec56481_2270_1_232 g))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_596 g f (ec56481_2270_1_232 g))) (ec56481_2270_1_5 (ec56481_2270_1_596 g f (ec56481_2270_1_232 g)) (ec56481_2270_1_193 g))) (@And.right (Nat.Prime (f (ec56481_2270_1_232 g))) (And (Not (ec56481_2270_1_10 (ec56481_2270_1_8
    (f (ec56481_2270_1_232 g))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_596 g f (ec56481_2270_1_232 g))) (ec56481_2270_1_5 (ec56481_2270_1_596 g f (ec56481_2270_1_232 g)) (ec56481_2270_1_193 g)))) (hf (ec56481_2270_1_232 g)))) (ec56481_2270_1_562 g f hf (ec56481_2270_1_232 g))))) (fun (i : Fin (ec56481_2270_1_6 g)) (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) ↦ @Decidable.casesOn.{0} (ec56481_2270_1_28 g i (ec56481_2270_1_232 g)) (fun (x : Decidable (ec56481_2270_1_28 g i (ec56481_2270_1_232 g))) ↦ ec56481_2270_1_576 g f i (ec56481_2270_1_583 g (fun (i : Fin (ec56481_2270_1_6 g)) ↦ @Classical.choose.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (fun (z : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) ↦ And (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.label g z) (And (∀ (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), ec56481_2270_1_10 (ec56481_2270_1_50 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g)) (ec56481_2270_1_40 (z t) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.z₀ g t))) (∀ (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), ec56481_2270_1_5 (ec56481_2270_1_15 (ec56481_2270_1_12 (z t))) (ec56481_2270_1_144 g)))) (@OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.helper g (f i) (@And.left (Nat.Prime (f i)) (And (Not (ec56481_2270_1_10
    (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_596 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_596 g f i) (ec56481_2270_1_193 g)))) (hf i)) (@And.left (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_596 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_596 g f i) (ec56481_2270_1_193 g))) (@And.right (Nat.Prime (f i)) (And (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_596 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_596 g f i) (ec56481_2270_1_193 g)))) (hf i))) (ec56481_2270_1_562 g f hf i))) i t)) (ec56481_2270_1_574 g i) (fun (h : Not (ec56481_2270_1_28 g i (ec56481_2270_1_232 g))) ↦ @ec56481_2270_1_587 g f (fun (i : Fin (ec56481_2270_1_6 g)) ↦ @Classical.choose.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (fun (z : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) ↦ And (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.label g z) (And (∀ (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), ec56481_2270_1_10 (ec56481_2270_1_50 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g)) (ec56481_2270_1_40 (z t) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.z₀ g t))) (∀ (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), ec56481_2270_1_5
    (ec56481_2270_1_15 (ec56481_2270_1_12 (z t))) (ec56481_2270_1_144 g)))) (@OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.helper g (f i) (@And.left (Nat.Prime (f i)) (And (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_596 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_596 g f i) (ec56481_2270_1_193 g)))) (hf i)) (@And.left (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_596 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_596 g f i) (ec56481_2270_1_193 g))) (@And.right (Nat.Prime (f i)) (And (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_596 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_596 g f i) (ec56481_2270_1_193 g)))) (hf i))) (ec56481_2270_1_562 g f hf i))) i t (ec56481_2270_1_589 g f i (ec56481_2270_1_590 g (fun (i : Fin (ec56481_2270_1_6 g)) ↦ @Classical.choose.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (fun (z : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) ↦ And (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.label g z) (And (∀ (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), ec56481_2270_1_10 (ec56481_2270_1_50 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))
    (ec56481_2270_1_40 (z t) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.z₀ g t))) (∀ (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), ec56481_2270_1_5 (ec56481_2270_1_15 (ec56481_2270_1_12 (z t))) (ec56481_2270_1_144 g)))) (@OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.helper g (f i) (@And.left (Nat.Prime (f i)) (And (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_596 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_596 g f i) (ec56481_2270_1_193 g)))) (hf i)) (@And.left (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_596 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_596 g f i) (ec56481_2270_1_193 g))) (@And.right (Nat.Prime (f i)) (And (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_596 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_596 g f i) (ec56481_2270_1_193 g)))) (hf i))) (ec56481_2270_1_562 g f hf i))) i t)) (@id.{0} (ec56481_2270_1_588 g f (fun (i : Fin (ec56481_2270_1_6 g)) ↦ @Classical.choose.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (fun (z : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) ↦ And (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.label g z) (And
    (∀ (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), ec56481_2270_1_10 (ec56481_2270_1_50 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g)) (ec56481_2270_1_40 (z t) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.z₀ g t))) (∀ (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), ec56481_2270_1_5 (ec56481_2270_1_15 (ec56481_2270_1_12 (z t))) (ec56481_2270_1_144 g)))) (@OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.helper g (f i) (@And.left (Nat.Prime (f i)) (And (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_596 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_596 g f i) (ec56481_2270_1_193 g)))) (hf i)) (@And.left (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_596 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_596 g f i) (ec56481_2270_1_193 g))) (@And.right (Nat.Prime (f i)) (And (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_596 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_596 g f i) (ec56481_2270_1_193 g)))) (hf i))) (ec56481_2270_1_562 g f hf i))) i t (ec56481_2270_1_589 g f i (ec56481_2270_1_590 g (fun (i : Fin (ec56481_2270_1_6 g)) ↦ @Classical.choose.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int)
    (fun (z : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) ↦ And (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.label g z) (And (∀ (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), ec56481_2270_1_10 (ec56481_2270_1_50 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g)) (ec56481_2270_1_40 (z t) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.z₀ g t))) (∀ (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), ec56481_2270_1_5 (ec56481_2270_1_15 (ec56481_2270_1_12 (z t))) (ec56481_2270_1_144 g)))) (@OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.helper g (f i) (@And.left (Nat.Prime (f i)) (And (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_596 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_596 g f i) (ec56481_2270_1_193 g)))) (hf i)) (@And.left (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_596 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_596 g f i) (ec56481_2270_1_193 g))) (@And.right (Nat.Prime (f i)) (And (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_596 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_596 g f i) (ec56481_2270_1_193 g)))) (hf i))) (ec56481_2270_1_562 g f hf i))) i t)))
    (@ec56481_2270_1_586 g (fun (i : Fin (ec56481_2270_1_6 g)) ↦ @Classical.choose.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (fun (z : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) ↦ And (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.label g z) (And (∀ (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), ec56481_2270_1_10 (ec56481_2270_1_50 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g)) (ec56481_2270_1_40 (z t) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.z₀ g t))) (∀ (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), ec56481_2270_1_5 (ec56481_2270_1_15 (ec56481_2270_1_12 (z t))) (ec56481_2270_1_144 g)))) (@OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.helper g (f i) (@And.left (Nat.Prime (f i)) (And (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_596 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_596 g f i) (ec56481_2270_1_193 g)))) (hf i)) (@And.left (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_596 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_596 g f i) (ec56481_2270_1_193 g))) (@And.right (Nat.Prime (f i)) (And (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g)))
    (And (ec56481_2270_1_151 g (ec56481_2270_1_596 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_596 g f i) (ec56481_2270_1_193 g)))) (hf i))) (ec56481_2270_1_562 g f hf i))) i t (ec56481_2270_1_590 g (fun (i : Fin (ec56481_2270_1_6 g)) ↦ @Classical.choose.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (fun (z : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) ↦ And (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.label g z) (And (∀ (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), ec56481_2270_1_10 (ec56481_2270_1_50 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g)) (ec56481_2270_1_40 (z t) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.z₀ g t))) (∀ (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), ec56481_2270_1_5 (ec56481_2270_1_15 (ec56481_2270_1_12 (z t))) (ec56481_2270_1_144 g)))) (@OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.helper g (f i) (@And.left (Nat.Prime (f i)) (And (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_596 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_596 g f i) (ec56481_2270_1_193 g)))) (hf i)) (@And.left (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_596 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_596 g f i)
    (ec56481_2270_1_193 g))) (@And.right (Nat.Prime (f i)) (And (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_596 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_596 g f i) (ec56481_2270_1_193 g)))) (hf i))) (ec56481_2270_1_562 g f hf i))) i t) (ec56481_2270_1_589 g f i) (@ec56481_2270_1_582 g (fun (i : Fin (ec56481_2270_1_6 g)) ↦ @Classical.choose.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (fun (z : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) ↦ And (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.label g z) (And (∀ (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), ec56481_2270_1_10 (ec56481_2270_1_50 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g)) (ec56481_2270_1_40 (z t) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.z₀ g t))) (∀ (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), ec56481_2270_1_5 (ec56481_2270_1_15 (ec56481_2270_1_12 (z t))) (ec56481_2270_1_144 g)))) (@OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.helper g (f i) (@And.left (Nat.Prime (f i)) (And (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_596 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_596 g f i) (ec56481_2270_1_193 g)))) (hf i)) (@And.left (Not
    (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_596 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_596 g f i) (ec56481_2270_1_193 g))) (@And.right (Nat.Prime (f i)) (And (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_596 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_596 g f i) (ec56481_2270_1_193 g)))) (hf i))) (ec56481_2270_1_562 g f hf i))) i t (ec56481_2270_1_573 g (fun (i : Fin (ec56481_2270_1_6 g)) ↦ @Classical.choose.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (fun (z : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) ↦ And (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.label g z) (And (∀ (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), ec56481_2270_1_10 (ec56481_2270_1_50 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g)) (ec56481_2270_1_40 (z t) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.z₀ g t))) (∀ (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), ec56481_2270_1_5 (ec56481_2270_1_15 (ec56481_2270_1_12 (z t))) (ec56481_2270_1_144 g)))) (@OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.helper g (f i) (@And.left (Nat.Prime (f i)) (And (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g)))
    (And (ec56481_2270_1_151 g (ec56481_2270_1_596 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_596 g f i) (ec56481_2270_1_193 g)))) (hf i)) (@And.left (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_596 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_596 g f i) (ec56481_2270_1_193 g))) (@And.right (Nat.Prime (f i)) (And (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_596 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_596 g f i) (ec56481_2270_1_193 g)))) (hf i))) (ec56481_2270_1_562 g f hf i))) i t) (@ec56481_2270_1_584 g (fun (i : Fin (ec56481_2270_1_6 g)) ↦ @Classical.choose.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (fun (z : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) ↦ And (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.label g z) (And (∀ (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), ec56481_2270_1_10 (ec56481_2270_1_50 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g)) (ec56481_2270_1_40 (z t) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.z₀ g t))) (∀ (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), ec56481_2270_1_5 (ec56481_2270_1_15 (ec56481_2270_1_12 (z t))) (ec56481_2270_1_144 g)))) (@OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.helper g
    (f i) (@And.left (Nat.Prime (f i)) (And (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_596 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_596 g f i) (ec56481_2270_1_193 g)))) (hf i)) (@And.left (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_596 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_596 g f i) (ec56481_2270_1_193 g))) (@And.right (Nat.Prime (f i)) (And (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_596 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_596 g f i) (ec56481_2270_1_193 g)))) (hf i))) (ec56481_2270_1_562 g f hf i))) i t (ec56481_2270_1_570 g (fun (i : Fin (ec56481_2270_1_6 g)) ↦ @Classical.choose.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (fun (z : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) ↦ And (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.label g z) (And (∀ (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), ec56481_2270_1_10 (ec56481_2270_1_50 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g)) (ec56481_2270_1_40 (z t) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.z₀ g t))) (∀ (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), ec56481_2270_1_5
    (ec56481_2270_1_15 (ec56481_2270_1_12 (z t))) (ec56481_2270_1_144 g)))) (@OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.helper g (f i) (@And.left (Nat.Prime (f i)) (And (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_596 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_596 g f i) (ec56481_2270_1_193 g)))) (hf i)) (@And.left (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_596 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_596 g f i) (ec56481_2270_1_193 g))) (@And.right (Nat.Prime (f i)) (And (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_596 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_596 g f i) (ec56481_2270_1_193 g)))) (hf i))) (ec56481_2270_1_562 g f hf i))) i t) ec56481_2270_1_40 (@ec56481_2270_1_585 g (fun (i : Fin (ec56481_2270_1_6 g)) ↦ @Classical.choose.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (fun (z : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) ↦ And (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.label g z) (And (∀ (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), ec56481_2270_1_10 (ec56481_2270_1_50 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))
    (ec56481_2270_1_40 (z t) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.z₀ g t))) (∀ (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), ec56481_2270_1_5 (ec56481_2270_1_15 (ec56481_2270_1_12 (z t))) (ec56481_2270_1_144 g)))) (@OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.helper g (f i) (@And.left (Nat.Prime (f i)) (And (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_596 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_596 g f i) (ec56481_2270_1_193 g)))) (hf i)) (@And.left (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_596 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_596 g f i) (ec56481_2270_1_193 g))) (@And.right (Nat.Prime (f i)) (And (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_596 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_596 g f i) (ec56481_2270_1_193 g)))) (hf i))) (ec56481_2270_1_562 g f hf i))) i (@Classical.choose.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (fun (z : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) ↦ And (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.label g z) (And (∀ (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), ec56481_2270_1_10
    (ec56481_2270_1_50 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g)) (ec56481_2270_1_40 (z t) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.z₀ g t))) (∀ (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), ec56481_2270_1_5 (ec56481_2270_1_15 (ec56481_2270_1_12 (z t))) (ec56481_2270_1_144 g)))) (@OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.helper g (f i) (@And.left (Nat.Prime (f i)) (And (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_596 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_596 g f i) (ec56481_2270_1_193 g)))) (hf i)) (@And.left (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_596 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_596 g f i) (ec56481_2270_1_193 g))) (@And.right (Nat.Prime (f i)) (And (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_596 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_596 g f i) (ec56481_2270_1_193 g)))) (hf i))) (ec56481_2270_1_562 g f hf i))) (@if_neg.{1} (ec56481_2270_1_28 g i (ec56481_2270_1_232 g)) (ec56481_2270_1_574 g i) h (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.z₀ g)
    (@Classical.choose.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (fun (z : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) ↦ And (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.label g z) (And (∀ (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), ec56481_2270_1_10 (ec56481_2270_1_50 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g)) (ec56481_2270_1_40 (z t) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.z₀ g t))) (∀ (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), ec56481_2270_1_5 (ec56481_2270_1_15 (ec56481_2270_1_12 (z t))) (ec56481_2270_1_144 g)))) (@OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.helper g (f i) (@And.left (Nat.Prime (f i)) (And (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_596 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_596 g f i) (ec56481_2270_1_193 g)))) (hf i)) (@And.left (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_596 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_596 g f i) (ec56481_2270_1_193 g))) (@And.right (Nat.Prime (f i)) (And (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_596 g f i))
    (ec56481_2270_1_5 (ec56481_2270_1_596 g f i) (ec56481_2270_1_193 g)))) (hf i))) (ec56481_2270_1_562 g f hf i)))) t)) (ec56481_2270_1_571 g t)))) (@And.left (∀ (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), ec56481_2270_1_10 (ec56481_2270_1_50 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g)) (ec56481_2270_1_40 (@Classical.choose.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (fun (z : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) ↦ And (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.label g z) (And (∀ (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), ec56481_2270_1_10 (ec56481_2270_1_50 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g)) (ec56481_2270_1_40 (z t) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.z₀ g t))) (∀ (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), ec56481_2270_1_5 (ec56481_2270_1_15 (ec56481_2270_1_12 (z t))) (ec56481_2270_1_144 g)))) (@OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.helper g (f i) (@And.left (Nat.Prime (f i)) (And (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_596 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_596 g f i) (ec56481_2270_1_193 g)))) (hf i)) (@And.left (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g)))
    (And (ec56481_2270_1_151 g (ec56481_2270_1_596 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_596 g f i) (ec56481_2270_1_193 g))) (@And.right (Nat.Prime (f i)) (And (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_596 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_596 g f i) (ec56481_2270_1_193 g)))) (hf i))) (ec56481_2270_1_562 g f hf i)) t) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.z₀ g t))) (∀ (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), ec56481_2270_1_5 (ec56481_2270_1_15 (ec56481_2270_1_12 (@Classical.choose.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (fun (z : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) ↦ And (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.label g z) (And (∀ (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), ec56481_2270_1_10 (ec56481_2270_1_50 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g)) (ec56481_2270_1_40 (z t) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.z₀ g t))) (∀ (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), ec56481_2270_1_5 (ec56481_2270_1_15 (ec56481_2270_1_12 (z t))) (ec56481_2270_1_144 g)))) (@OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.helper g (f i) (@And.left (Nat.Prime (f i)) (And (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g)))
    (And (ec56481_2270_1_151 g (ec56481_2270_1_596 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_596 g f i) (ec56481_2270_1_193 g)))) (hf i)) (@And.left (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_596 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_596 g f i) (ec56481_2270_1_193 g))) (@And.right (Nat.Prime (f i)) (And (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_596 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_596 g f i) (ec56481_2270_1_193 g)))) (hf i))) (ec56481_2270_1_562 g f hf i)) t))) (ec56481_2270_1_144 g)) (@And.right (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.label g (@Classical.choose.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (fun (z : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) ↦ And (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.label g z) (And (∀ (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), ec56481_2270_1_10 (ec56481_2270_1_50 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g)) (ec56481_2270_1_40 (z t) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.z₀ g t))) (∀ (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), ec56481_2270_1_5 (ec56481_2270_1_15 (ec56481_2270_1_12 (z t))) (ec56481_2270_1_144 g))))
    (@OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.helper g (f i) (@And.left (Nat.Prime (f i)) (And (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_596 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_596 g f i) (ec56481_2270_1_193 g)))) (hf i)) (@And.left (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_596 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_596 g f i) (ec56481_2270_1_193 g))) (@And.right (Nat.Prime (f i)) (And (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_596 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_596 g f i) (ec56481_2270_1_193 g)))) (hf i))) (ec56481_2270_1_562 g f hf i)))) (And (∀ (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), ec56481_2270_1_10 (ec56481_2270_1_50 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g)) (ec56481_2270_1_40 (@Classical.choose.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (fun (z : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) ↦ And (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.label g z) (And (∀ (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), ec56481_2270_1_10 (ec56481_2270_1_50
    (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g)) (ec56481_2270_1_40 (z t) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.z₀ g t))) (∀ (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), ec56481_2270_1_5 (ec56481_2270_1_15 (ec56481_2270_1_12 (z t))) (ec56481_2270_1_144 g)))) (@OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.helper g (f i) (@And.left (Nat.Prime (f i)) (And (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_596 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_596 g f i) (ec56481_2270_1_193 g)))) (hf i)) (@And.left (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_596 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_596 g f i) (ec56481_2270_1_193 g))) (@And.right (Nat.Prime (f i)) (And (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_596 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_596 g f i) (ec56481_2270_1_193 g)))) (hf i))) (ec56481_2270_1_562 g f hf i)) t) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.z₀ g t))) (∀ (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), ec56481_2270_1_5 (ec56481_2270_1_15 (ec56481_2270_1_12 (@Classical.choose.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int)
    (fun (z : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) ↦ And (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.label g z) (And (∀ (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), ec56481_2270_1_10 (ec56481_2270_1_50 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g)) (ec56481_2270_1_40 (z t) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.z₀ g t))) (∀ (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), ec56481_2270_1_5 (ec56481_2270_1_15 (ec56481_2270_1_12 (z t))) (ec56481_2270_1_144 g)))) (@OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.helper g (f i) (@And.left (Nat.Prime (f i)) (And (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_596 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_596 g f i) (ec56481_2270_1_193 g)))) (hf i)) (@And.left (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_596 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_596 g f i) (ec56481_2270_1_193 g))) (@And.right (Nat.Prime (f i)) (And (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_596 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_596 g f i) (ec56481_2270_1_193 g)))) (hf i))) (ec56481_2270_1_562 g f hf i)) t)))
    (ec56481_2270_1_144 g))) (@Classical.choose_spec.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (fun (z : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) ↦ And (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.label g z) (And (∀ (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), ec56481_2270_1_10 (ec56481_2270_1_50 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g)) (ec56481_2270_1_40 (z t) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.z₀ g t))) (∀ (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), ec56481_2270_1_5 (ec56481_2270_1_15 (ec56481_2270_1_12 (z t))) (ec56481_2270_1_144 g)))) (@OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.helper g (f i) (@And.left (Nat.Prime (f i)) (And (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_597 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_597 g f i) (ec56481_2270_1_193 g)))) (hf i)) (@And.left (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_597 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_597 g f i) (ec56481_2270_1_193 g))) (@And.right (Nat.Prime (f i)) (And (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g
    (ec56481_2270_1_597 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_597 g f i) (ec56481_2270_1_193 g)))) (hf i))) (ec56481_2270_1_562 g f hf i)))) t)) fun (h : ec56481_2270_1_28 g i (ec56481_2270_1_232 g)) ↦ @ec56481_2270_1_587 g f (fun (i : Fin (ec56481_2270_1_6 g)) ↦ @Classical.choose.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (fun (z : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) ↦ And (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.label g z) (And (∀ (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), ec56481_2270_1_10 (ec56481_2270_1_50 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g)) (ec56481_2270_1_40 (z t) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.z₀ g t))) (∀ (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), ec56481_2270_1_5 (ec56481_2270_1_15 (ec56481_2270_1_12 (z t))) (ec56481_2270_1_144 g)))) (@OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.helper g (f i) (@And.left (Nat.Prime (f i)) (And (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_596 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_596 g f i) (ec56481_2270_1_193 g)))) (hf i)) (@And.left (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_596 g f i)) (ec56481_2270_1_5
    (ec56481_2270_1_596 g f i) (ec56481_2270_1_193 g))) (@And.right (Nat.Prime (f i)) (And (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_596 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_596 g f i) (ec56481_2270_1_193 g)))) (hf i))) (ec56481_2270_1_562 g f hf i))) i t (ec56481_2270_1_593 g f i (ec56481_2270_1_592 g t)) (@id.{0} (ec56481_2270_1_588 g f (fun (i : Fin (ec56481_2270_1_6 g)) ↦ @Classical.choose.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (fun (z : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) ↦ And (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.label g z) (And (∀ (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), ec56481_2270_1_10 (ec56481_2270_1_50 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g)) (ec56481_2270_1_40 (z t) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.z₀ g t))) (∀ (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), ec56481_2270_1_5 (ec56481_2270_1_15 (ec56481_2270_1_12 (z t))) (ec56481_2270_1_144 g)))) (@OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.helper g (f i) (@And.left (Nat.Prime (f i)) (And (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_596 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_596 g f i)
    (ec56481_2270_1_193 g)))) (hf i)) (@And.left (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_596 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_596 g f i) (ec56481_2270_1_193 g))) (@And.right (Nat.Prime (f i)) (And (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_596 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_596 g f i) (ec56481_2270_1_193 g)))) (hf i))) (ec56481_2270_1_562 g f hf i))) i t (ec56481_2270_1_593 g f i (ec56481_2270_1_592 g t))) (@ec56481_2270_1_586 g (fun (i : Fin (ec56481_2270_1_6 g)) ↦ @Classical.choose.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (fun (z : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) ↦ And (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.label g z) (And (∀ (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), ec56481_2270_1_10 (ec56481_2270_1_50 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g)) (ec56481_2270_1_40 (z t) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.z₀ g t))) (∀ (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), ec56481_2270_1_5 (ec56481_2270_1_15 (ec56481_2270_1_12 (z t))) (ec56481_2270_1_144 g)))) (@OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.helper g (f i) (@And.left
    (Nat.Prime (f i)) (And (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_596 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_596 g f i) (ec56481_2270_1_193 g)))) (hf i)) (@And.left (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_596 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_596 g f i) (ec56481_2270_1_193 g))) (@And.right (Nat.Prime (f i)) (And (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_596 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_596 g f i) (ec56481_2270_1_193 g)))) (hf i))) (ec56481_2270_1_562 g f hf i))) i t (ec56481_2270_1_592 g t) (ec56481_2270_1_593 g f i) (@ec56481_2270_1_582 g (fun (i : Fin (ec56481_2270_1_6 g)) ↦ @Classical.choose.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (fun (z : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) ↦ And (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.label g z) (And (∀ (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), ec56481_2270_1_10 (ec56481_2270_1_50 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g)) (ec56481_2270_1_40 (z t) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.z₀ g t))) (∀ (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), ec56481_2270_1_5
    (ec56481_2270_1_15 (ec56481_2270_1_12 (z t))) (ec56481_2270_1_144 g)))) (@OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.helper g (f i) (@And.left (Nat.Prime (f i)) (And (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_596 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_596 g f i) (ec56481_2270_1_193 g)))) (hf i)) (@And.left (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_596 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_596 g f i) (ec56481_2270_1_193 g))) (@And.right (Nat.Prime (f i)) (And (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_596 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_596 g f i) (ec56481_2270_1_193 g)))) (hf i))) (ec56481_2270_1_562 g f hf i))) i t (ec56481_2270_1_572 g t) (@ec56481_2270_1_584 g (fun (i : Fin (ec56481_2270_1_6 g)) ↦ @Classical.choose.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (fun (z : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) ↦ And (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.label g z) (And (∀ (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), ec56481_2270_1_10 (ec56481_2270_1_50 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))
    (ec56481_2270_1_40 (z t) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.z₀ g t))) (∀ (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), ec56481_2270_1_5 (ec56481_2270_1_15 (ec56481_2270_1_12 (z t))) (ec56481_2270_1_144 g)))) (@OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.helper g (f i) (@And.left (Nat.Prime (f i)) (And (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_596 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_596 g f i) (ec56481_2270_1_193 g)))) (hf i)) (@And.left (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_596 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_596 g f i) (ec56481_2270_1_193 g))) (@And.right (Nat.Prime (f i)) (And (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_596 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_596 g f i) (ec56481_2270_1_193 g)))) (hf i))) (ec56481_2270_1_562 g f hf i))) i t (ec56481_2270_1_591 g t) ec56481_2270_1_40 (@ec56481_2270_1_585 g (fun (i : Fin (ec56481_2270_1_6 g)) ↦ @Classical.choose.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (fun (z : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) ↦ And (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.label g z)
    (And (∀ (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), ec56481_2270_1_10 (ec56481_2270_1_50 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g)) (ec56481_2270_1_40 (z t) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.z₀ g t))) (∀ (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), ec56481_2270_1_5 (ec56481_2270_1_15 (ec56481_2270_1_12 (z t))) (ec56481_2270_1_144 g)))) (@OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.helper g (f i) (@And.left (Nat.Prime (f i)) (And (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_596 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_596 g f i) (ec56481_2270_1_193 g)))) (hf i)) (@And.left (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_596 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_596 g f i) (ec56481_2270_1_193 g))) (@And.right (Nat.Prime (f i)) (And (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_596 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_596 g f i) (ec56481_2270_1_193 g)))) (hf i))) (ec56481_2270_1_562 g f hf i))) i (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.z₀ g) (@if_pos.{1} (ec56481_2270_1_28 g i (ec56481_2270_1_232 g))
    (ec56481_2270_1_574 g i) h (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.z₀ g) (@Classical.choose.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (fun (z : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) ↦ And (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.label g z) (And (∀ (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), ec56481_2270_1_10 (ec56481_2270_1_50 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g)) (ec56481_2270_1_40 (z t) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.z₀ g t))) (∀ (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), ec56481_2270_1_5 (ec56481_2270_1_15 (ec56481_2270_1_12 (z t))) (ec56481_2270_1_144 g)))) (@OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.helper g (f i) (@And.left (Nat.Prime (f i)) (And (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_596 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_596 g f i) (ec56481_2270_1_193 g)))) (hf i)) (@And.left (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_596 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_596 g f i) (ec56481_2270_1_193 g))) (@And.right (Nat.Prime (f i)) (And
    (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_596 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_596 g f i) (ec56481_2270_1_193 g)))) (hf i))) (ec56481_2270_1_562 g f hf i)))) t)) (ec56481_2270_1_591 g t)))) (@Eq.mpr.{0} (ec56481_2270_1_593 g f i (ec56481_2270_1_592 g t)) (ec56481_2270_1_593 g f i ec56481_2270_1_55) (@id.{0} (@Eq.{1} Prop (ec56481_2270_1_593 g f i (ec56481_2270_1_592 g t)) (ec56481_2270_1_593 g f i ec56481_2270_1_55)) (@ec56481_2270_1_0 (@ec56481_2270_1_16 (@instHSub.{0} Int (@SubNegMonoid.toSub.{0} Int ec56481_2270_1_1)) (ec56481_2270_1_591 g t) (ec56481_2270_1_591 g t)) ec56481_2270_1_55 (fun (_a : Int) ↦ ec56481_2270_1_593 g f i _a) (@sub_self.{0} Int Int.instAddGroup (ec56481_2270_1_591 g t)))) (@dvd_zero.{0} Int (@NonUnitalSemiring.toSemigroupWithZero.{0} Int (@NonUnitalCommSemiring.toNonUnitalSemiring.{0} Int (@NonUnitalCommRing.toNonUnitalCommSemiring.{0} Int (@CommRing.toNonUnitalCommRing.{0} Int Int.instCommRing)))) (ec56481_2270_1_575 g f i)))) fun (i : Fin (ec56481_2270_1_6 g)) (hne : @Ne.{1} (Fin (ec56481_2270_1_6 g)) i (ec56481_2270_1_232 g)) ↦ @Eq.mpr.{0} (∀ (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), ec56481_2270_1_5 (ec56481_2270_1_15 (ec56481_2270_1_12 (ec56481_2270_1_595 g (fun (i : Fin (ec56481_2270_1_6 g)) ↦ @Classical.choose.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (fun (z : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) ↦ And
    (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.label g z) (And (∀ (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), ec56481_2270_1_10 (ec56481_2270_1_50 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g)) (ec56481_2270_1_40 (z t) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.z₀ g t))) (∀ (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), ec56481_2270_1_5 (ec56481_2270_1_15 (ec56481_2270_1_12 (z t))) (ec56481_2270_1_144 g)))) (@OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.helper g (f i) (@And.left (Nat.Prime (f i)) (And (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_596 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_596 g f i) (ec56481_2270_1_193 g)))) (hf i)) (@And.left (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_596 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_596 g f i) (ec56481_2270_1_193 g))) (@And.right (Nat.Prime (f i)) (And (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_596 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_596 g f i) (ec56481_2270_1_193 g)))) (hf i))) (ec56481_2270_1_562 g f hf i))) i t))) (ec56481_2270_1_144 g)) (∀ (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), ec56481_2270_1_5
    (ec56481_2270_1_15 (ec56481_2270_1_12 (@Classical.choose.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (fun (z : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) ↦ And (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.label g z) (And (∀ (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), ec56481_2270_1_10 (ec56481_2270_1_50 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g)) (ec56481_2270_1_40 (z t) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.z₀ g t))) (∀ (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), ec56481_2270_1_5 (ec56481_2270_1_15 (ec56481_2270_1_12 (z t))) (ec56481_2270_1_144 g)))) (@OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.helper g (f i) (@And.left (Nat.Prime (f i)) (And (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_596 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_596 g f i) (ec56481_2270_1_193 g)))) (hf i)) (@And.left (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_596 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_596 g f i) (ec56481_2270_1_193 g))) (@And.right (Nat.Prime (f i)) (And (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g
    (ec56481_2270_1_596 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_596 g f i) (ec56481_2270_1_193 g)))) (hf i))) (ec56481_2270_1_562 g f hf i)) t))) (ec56481_2270_1_144 g)) (@id.{0} (@Eq.{1} Prop (∀ (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), ec56481_2270_1_5 (ec56481_2270_1_15 (ec56481_2270_1_12 (ec56481_2270_1_595 g (fun (i : Fin (ec56481_2270_1_6 g)) ↦ @Classical.choose.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (fun (z : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) ↦ And (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.label g z) (And (∀ (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), ec56481_2270_1_10 (ec56481_2270_1_50 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g)) (ec56481_2270_1_40 (z t) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.z₀ g t))) (∀ (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), ec56481_2270_1_5 (ec56481_2270_1_15 (ec56481_2270_1_12 (z t))) (ec56481_2270_1_144 g)))) (@OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.helper g (f i) (@And.left (Nat.Prime (f i)) (And (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_596 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_596 g f i) (ec56481_2270_1_193 g)))) (hf i)) (@And.left (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g)))
    (And (ec56481_2270_1_151 g (ec56481_2270_1_596 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_596 g f i) (ec56481_2270_1_193 g))) (@And.right (Nat.Prime (f i)) (And (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_596 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_596 g f i) (ec56481_2270_1_193 g)))) (hf i))) (ec56481_2270_1_562 g f hf i))) i t))) (ec56481_2270_1_144 g)) (∀ (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), ec56481_2270_1_5 (ec56481_2270_1_15 (ec56481_2270_1_12 (@Classical.choose.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (fun (z : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) ↦ And (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.label g z) (And (∀ (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), ec56481_2270_1_10 (ec56481_2270_1_50 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g)) (ec56481_2270_1_40 (z t) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.z₀ g t))) (∀ (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), ec56481_2270_1_5 (ec56481_2270_1_15 (ec56481_2270_1_12 (z t))) (ec56481_2270_1_144 g)))) (@OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.helper g (f i) (@And.left (Nat.Prime (f i)) (And (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g)))
    (And (ec56481_2270_1_151 g (ec56481_2270_1_596 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_596 g f i) (ec56481_2270_1_193 g)))) (hf i)) (@And.left (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_596 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_596 g f i) (ec56481_2270_1_193 g))) (@And.right (Nat.Prime (f i)) (And (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_596 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_596 g f i) (ec56481_2270_1_193 g)))) (hf i))) (ec56481_2270_1_562 g f hf i)) t))) (ec56481_2270_1_144 g))) (@congrArg.{1, 1} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) Prop (ec56481_2270_1_595 g (fun (i : Fin (ec56481_2270_1_6 g)) ↦ @Classical.choose.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (fun (z : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) ↦ And (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.label g z) (And (∀ (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), ec56481_2270_1_10 (ec56481_2270_1_50 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g)) (ec56481_2270_1_40 (z t) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.z₀ g t))) (∀ (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), ec56481_2270_1_5
    (ec56481_2270_1_15 (ec56481_2270_1_12 (z t))) (ec56481_2270_1_144 g)))) (@OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.helper g (f i) (@And.left (Nat.Prime (f i)) (And (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_596 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_596 g f i) (ec56481_2270_1_193 g)))) (hf i)) (@And.left (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_596 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_596 g f i) (ec56481_2270_1_193 g))) (@And.right (Nat.Prime (f i)) (And (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_596 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_596 g f i) (ec56481_2270_1_193 g)))) (hf i))) (ec56481_2270_1_562 g f hf i))) i) (@Classical.choose.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (fun (z : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) ↦ And (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.label g z) (And (∀ (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), ec56481_2270_1_10 (ec56481_2270_1_50 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g)) (ec56481_2270_1_40 (z t) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.z₀ g t)))
    (∀ (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), ec56481_2270_1_5 (ec56481_2270_1_15 (ec56481_2270_1_12 (z t))) (ec56481_2270_1_144 g)))) (@OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.helper g (f i) (@And.left (Nat.Prime (f i)) (And (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_596 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_596 g f i) (ec56481_2270_1_193 g)))) (hf i)) (@And.left (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_596 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_596 g f i) (ec56481_2270_1_193 g))) (@And.right (Nat.Prime (f i)) (And (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_596 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_596 g f i) (ec56481_2270_1_193 g)))) (hf i))) (ec56481_2270_1_562 g f hf i))) (fun (_a : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) ↦ ∀ (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), ec56481_2270_1_5 (ec56481_2270_1_15 (ec56481_2270_1_12 (_a t))) (ec56481_2270_1_144 g)) (@if_neg.{1} (ec56481_2270_1_28 g i (ec56481_2270_1_232 g)) (ec56481_2270_1_594 g i) hne (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.z₀ g)
    (@Classical.choose.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (fun (z : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) ↦ And (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.label g z) (And (∀ (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), ec56481_2270_1_10 (ec56481_2270_1_50 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g)) (ec56481_2270_1_40 (z t) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.z₀ g t))) (∀ (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), ec56481_2270_1_5 (ec56481_2270_1_15 (ec56481_2270_1_12 (z t))) (ec56481_2270_1_144 g)))) (@OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.helper g (f i) (@And.left (Nat.Prime (f i)) (And (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_596 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_596 g f i) (ec56481_2270_1_193 g)))) (hf i)) (@And.left (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_596 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_596 g f i) (ec56481_2270_1_193 g))) (@And.right (Nat.Prime (f i)) (And (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_596 g f i))
    (ec56481_2270_1_5 (ec56481_2270_1_596 g f i) (ec56481_2270_1_193 g)))) (hf i))) (ec56481_2270_1_562 g f hf i)))))) (@And.right (∀ (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), ec56481_2270_1_10 (ec56481_2270_1_50 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g)) (ec56481_2270_1_40 (@Classical.choose.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (fun (z : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) ↦ And (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.label g z) (And (∀ (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), ec56481_2270_1_10 (ec56481_2270_1_50 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g)) (ec56481_2270_1_40 (z t) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.z₀ g t))) (∀ (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), ec56481_2270_1_5 (ec56481_2270_1_15 (ec56481_2270_1_12 (z t))) (ec56481_2270_1_144 g)))) (@OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.helper g (f i) (@And.left (Nat.Prime (f i)) (And (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_596 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_596 g f i) (ec56481_2270_1_193 g)))) (hf i)) (@And.left (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g)))
    (And (ec56481_2270_1_151 g (ec56481_2270_1_596 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_596 g f i) (ec56481_2270_1_193 g))) (@And.right (Nat.Prime (f i)) (And (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_596 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_596 g f i) (ec56481_2270_1_193 g)))) (hf i))) (ec56481_2270_1_562 g f hf i)) t) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.z₀ g t))) (∀ (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), ec56481_2270_1_5 (ec56481_2270_1_15 (ec56481_2270_1_12 (@Classical.choose.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (fun (z : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) ↦ And (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.label g z) (And (∀ (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), ec56481_2270_1_10 (ec56481_2270_1_50 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g)) (ec56481_2270_1_40 (z t) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.z₀ g t))) (∀ (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), ec56481_2270_1_5 (ec56481_2270_1_15 (ec56481_2270_1_12 (z t))) (ec56481_2270_1_144 g)))) (@OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.helper g (f i) (@And.left (Nat.Prime (f i)) (And (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g)))
    (And (ec56481_2270_1_151 g (ec56481_2270_1_596 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_596 g f i) (ec56481_2270_1_193 g)))) (hf i)) (@And.left (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_596 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_596 g f i) (ec56481_2270_1_193 g))) (@And.right (Nat.Prime (f i)) (And (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_596 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_596 g f i) (ec56481_2270_1_193 g)))) (hf i))) (ec56481_2270_1_562 g f hf i)) t))) (ec56481_2270_1_144 g)) (@And.right (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.label g (@Classical.choose.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (fun (z : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) ↦ And (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.label g z) (And (∀ (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), ec56481_2270_1_10 (ec56481_2270_1_50 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g)) (ec56481_2270_1_40 (z t) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.z₀ g t))) (∀ (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), ec56481_2270_1_5 (ec56481_2270_1_15 (ec56481_2270_1_12 (z t))) (ec56481_2270_1_144 g))))
    (@OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.helper g (f i) (@And.left (Nat.Prime (f i)) (And (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_596 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_596 g f i) (ec56481_2270_1_193 g)))) (hf i)) (@And.left (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_596 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_596 g f i) (ec56481_2270_1_193 g))) (@And.right (Nat.Prime (f i)) (And (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_596 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_596 g f i) (ec56481_2270_1_193 g)))) (hf i))) (ec56481_2270_1_562 g f hf i)))) (And (∀ (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), ec56481_2270_1_10 (ec56481_2270_1_50 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g)) (ec56481_2270_1_40 (@Classical.choose.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (fun (z : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) ↦ And (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.label g z) (And (∀ (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), ec56481_2270_1_10 (ec56481_2270_1_50
    (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g)) (ec56481_2270_1_40 (z t) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.z₀ g t))) (∀ (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), ec56481_2270_1_5 (ec56481_2270_1_15 (ec56481_2270_1_12 (z t))) (ec56481_2270_1_144 g)))) (@OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.helper g (f i) (@And.left (Nat.Prime (f i)) (And (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_596 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_596 g f i) (ec56481_2270_1_193 g)))) (hf i)) (@And.left (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_596 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_596 g f i) (ec56481_2270_1_193 g))) (@And.right (Nat.Prime (f i)) (And (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_596 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_596 g f i) (ec56481_2270_1_193 g)))) (hf i))) (ec56481_2270_1_562 g f hf i)) t) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.z₀ g t))) (∀ (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), ec56481_2270_1_5 (ec56481_2270_1_15 (ec56481_2270_1_12 (@Classical.choose.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int)
    (fun (z : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) ↦ And (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.label g z) (And (∀ (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), ec56481_2270_1_10 (ec56481_2270_1_50 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g)) (ec56481_2270_1_40 (z t) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.z₀ g t))) (∀ (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), ec56481_2270_1_5 (ec56481_2270_1_15 (ec56481_2270_1_12 (z t))) (ec56481_2270_1_144 g)))) (@OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.helper g (f i) (@And.left (Nat.Prime (f i)) (And (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_596 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_596 g f i) (ec56481_2270_1_193 g)))) (hf i)) (@And.left (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_596 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_596 g f i) (ec56481_2270_1_193 g))) (@And.right (Nat.Prime (f i)) (And (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_596 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_596 g f i) (ec56481_2270_1_193 g)))) (hf i))) (ec56481_2270_1_562 g f hf i)) t)))
    (ec56481_2270_1_144 g))) (@Classical.choose_spec.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (fun (z : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) ↦ And (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.label g z) (And (∀ (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), ec56481_2270_1_10 (ec56481_2270_1_50 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g)) (ec56481_2270_1_40 (z t) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.z₀ g t))) (∀ (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), ec56481_2270_1_5 (ec56481_2270_1_15 (ec56481_2270_1_12 (z t))) (ec56481_2270_1_144 g)))) (@OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.helper g (f i) (@And.left (Nat.Prime (f i)) (And (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_597 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_597 g f i) (ec56481_2270_1_193 g)))) (hf i)) (@And.left (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g (ec56481_2270_1_597 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_597 g f i) (ec56481_2270_1_193 g))) (@And.right (Nat.Prime (f i)) (And (Not (ec56481_2270_1_10 (ec56481_2270_1_8 (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (ec56481_2270_1_151 g
    (ec56481_2270_1_597 g f i)) (ec56481_2270_1_5 (ec56481_2270_1_597 g f i) (ec56481_2270_1_193 g)))) (hf i))) (ec56481_2270_1_562 g f hf i))))))

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
theorem labels : Nonempty g.Labels := by
  exact (ec56481_2270_1_559 g (ec56481_2270_1_598 g))

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_ProbeBounds
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom.instFiniteConfig _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.instFiniteConfig _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

-- Plan.Point.dvd_S


/-!
# Size and divisibility bounds for the probes

We bound the ℓ¹-norm of each row in terms of the degree, the input radius and
the coefficient norm. The row bound controls the cost of taking linear
combinations of columns. At the target, the degree saving of the first probe
at infinity and the large divisor of the second probe give the required gain.
-/

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement

open Real (exp log)
open MvPolynomial OAI.NumberTheory.Transcendence.PolyAction OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

variable (g : JetAgreement)

variable (T : ℕ)

@[reducible] noncomputable def ec24948_3334_1_85 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g)

@[reducible] noncomputable def ec24948_3334_1_90 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g)

@[reducible] noncomputable def ec24948_3334_1_93 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g)

@[reducible] noncomputable def ec24948_3334_1_148 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec24948_3334_1_90 g)

@[reducible] noncomputable def ec24948_3334_1_151 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec24948_3334_1_90 g)

@[reducible] noncomputable def ec24948_3334_1_186 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (T : Nat) → Bool → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Row g T → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T → Int :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (b : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Row g T) ↦ OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.full g T (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.z₀ g) a b

@[reducible] noncomputable def ec24948_3334_1_212 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (T : Nat) → Bool → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Row g T → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T → Int :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (b : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Row g T) (c : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T) ↦ ec24948_3334_1_186 g T a b c

@[reducible] noncomputable def ec24948_3334_1_256 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_3334_1_174 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g)

@[reducible] noncomputable def ec24948_3334_1_263 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_3334_1_90 g) ec24948_3334_1_92

@[reducible] noncomputable def ec24948_3334_1_272 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_3334_1_170 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g)

@[reducible] noncomputable def ec24948_3334_1_317 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec24948_3334_1_198

@[reducible] noncomputable def ec24948_3334_1_322 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_170 A (ec24948_3334_1_36 g a)

@[reducible] noncomputable def ec24948_3334_1_345 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (T : Nat) → Fintype.{0} (OAI.NumberTheory.Transcendence.PolyAction.Mon.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.depth g T)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.PolyAction.Mon.instFintypeOfFinite.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.depth g T) (@Finite.of_fintype.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.fin g))

@[reducible] noncomputable def ec24948_3334_1_395 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (T : Nat) → Bool → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Row g T → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (b : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Row g T) (c : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T) ↦ @Norm.norm.{0} Int (@NormedAddCommGroup.toNorm.{0} Int Int.instNormedAddCommGroup) (ec24948_3334_1_212 g T a b c)

@[reducible] noncomputable def ec24948_3334_1_399 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_3334_1_174 (ec24948_3334_1_82 T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g)

@[reducible] noncomputable def ec24948_3334_1_405 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_3334_1_249 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g)

@[reducible] noncomputable def ec24948_3334_1_421 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ Real.exp (ec24948_3334_1_405 g)

@[reducible] noncomputable def ec24948_3334_1_428 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_3334_1_256 g ec24948_3334_1_138

@[reducible] noncomputable def ec24948_3334_1_429 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (T : Nat) → Bool → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Row g T → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (b : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Row g T) (c : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T) ↦ ec24948_3334_1_91 (ec24948_3334_1_79 (ec24948_3334_1_212 g T a b c))

@[reducible] noncomputable def ec24948_3334_1_434 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (T : Nat) → Finset.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @Finset.univ.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T) (ec24948_3334_1_345 g T)

@[reducible] noncomputable def ec24948_3334_1_464 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_3334_1_174 ec24948_3334_1_206 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g)

@[reducible] noncomputable def ec24948_3334_1_487 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (T : Nat) → Bool → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Row g T → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (b : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Row g T) (c : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T) ↦ ec24948_3334_1_169 (ec24948_3334_1_186 g T a b c)

@[reducible] noncomputable def ec24948_3334_1_488 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec24948_3334_1_33) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_3334_1_124 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) ec24948_3334_1_303

@[reducible] noncomputable def ec24948_3334_1_490 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_170 (ec24948_3334_1_322 g a A)

@[reducible] noncomputable def ec24948_3334_1_495 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @Inv.inv.{0} Real (@InvOneClass.toInv.{0} Real (@DivInvOneMonoid.toInvOneClass.{0} Real (@DivisionMonoid.toDivInvOneMonoid.{0} Real (@DivisionCommMonoid.toDivisionMonoid.{0} Real (@CommGroupWithZero.toDivisionCommMonoid.{0} Real (@Semifield.toCommGroupWithZero.{0} Real ec24948_3334_1_49)))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g)

@[reducible] noncomputable def ec24948_3334_1_496 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45035996268736293342359322624000) ec24948_3334_1_473

@[reducible] noncomputable def ec24948_3334_1_499 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6553600000276917964500) ec24948_3334_1_472

@[reducible] noncomputable def ec24948_3334_1_504 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec24948_3334_1_464 g)

@[reducible] noncomputable def ec24948_3334_1_506 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6553600001276917964800) ec24948_3334_1_459

@[reducible] noncomputable def ec24948_3334_1_510 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec24948_3334_1_13) :=
  ec24948_3334_1_130 ec24948_3334_1_80 ec24948_3334_1_350

@[reducible] noncomputable def ec24948_3334_1_511 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec24948_3334_1_52) :=
  ec24948_3334_1_120 ec24948_3334_1_95 ec24948_3334_1_349

@[reducible] noncomputable def ec24948_3334_1_512 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) ec24948_3334_1_66) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) ec24948_3334_1_66 ec24948_3334_1_89 ec24948_3334_1_331

@[reducible] noncomputable def ec24948_3334_1_514 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) ec24948_3334_1_44) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) ec24948_3334_1_44 ec24948_3334_1_80 ec24948_3334_1_312

@[reducible] noncomputable def ec24948_3334_1_515 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24948_3334_1_504 g)

@[reducible] noncomputable def ec24948_3334_1_516 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1752) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1752) ec24948_3334_1_65) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1752) ec24948_3334_1_65 ec24948_3334_1_92 ec24948_3334_1_324

@[reducible] noncomputable def ec24948_3334_1_518 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_3334_1_21 (ec24948_3334_1_464 g)

@[reducible] noncomputable def ec24948_3334_1_519 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec24948_3334_1_13) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_3334_1_130 (ec24948_3334_1_90 g) ec24948_3334_1_350

@[reducible] noncomputable def ec24948_3334_1_520 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_490 g a A (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.margin g)

@[reducible] noncomputable def ec24948_3334_1_521 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6400) (ec24948_3334_1_504 g)

@[reducible] noncomputable def ec24948_3334_1_523 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_3334_1_94 (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real (@GroupWithZero.toDivInvMonoid.{0} Real ec24948_3334_1_189))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g)

@[reducible] noncomputable def ec24948_3334_1_524 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6553600001276917964800) ec24948_3334_1_506

@[reducible] noncomputable def ec24948_3334_1_525 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6553600000276917964500) ec24948_3334_1_499

@[reducible] noncomputable def ec24948_3334_1_528 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45035996268736293342359322624000) ec24948_3334_1_496

@[reducible] noncomputable def ec24948_3334_1_529 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ Real.exp (ec24948_3334_1_523 g)

@[reducible] noncomputable def ec24948_3334_1_532 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) (nat_lit 1) (ec24948_3334_1_464 g) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20))

@[reducible] noncomputable def ec24948_3334_1_535 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec24948_3334_1_518 g)

@[reducible] noncomputable def ec24948_3334_1_539 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6553600001276917964800) ec24948_3334_1_524

@[reducible] noncomputable def ec24948_3334_1_540 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45035996268736293342359322624000) ec24948_3334_1_528

@[reducible] noncomputable def ec24948_3334_1_543 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6553600000276917964500) ec24948_3334_1_525

@[reducible] noncomputable def ec24948_3334_1_544 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6400) (ec24948_3334_1_535 g)

@[reducible] noncomputable def ec24948_3334_1_546 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15866920) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15866920) ec24948_3334_1_14) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15866920) ec24948_3334_1_14 ec24948_3334_1_207 ec24948_3334_1_348

@[reducible] noncomputable def ec24948_3334_1_553 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45035996268736293342359322624000) ec24948_3334_1_540

@[reducible] noncomputable def ec24948_3334_1_562 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6553600001276917964800) ec24948_3334_1_539

@[reducible] noncomputable def ec24948_3334_1_563 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_3334_1_351 (ec24948_3334_1_421 g)

@[reducible] noncomputable def ec24948_3334_1_568 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_3334_1_184 (ec24948_3334_1_488 g)

@[reducible] noncomputable def ec24948_3334_1_571 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6553600000276917964500) ec24948_3334_1_543

@[reducible] noncomputable def ec24948_3334_1_576 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45035996268736293342359322624000) ec24948_3334_1_553

@[reducible] noncomputable def ec24948_3334_1_577 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6553600001276917964800) ec24948_3334_1_562

@[reducible] noncomputable def ec24948_3334_1_579 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6553600000276917964500) ec24948_3334_1_571

@[reducible] noncomputable def ec24948_3334_1_598 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6553600001276917964800) ec24948_3334_1_577

@[reducible] noncomputable def ec24948_3334_1_599 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 673028) ec24948_3334_1_115 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 673028) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 673028) ec24948_3334_1_115) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 673028) ec24948_3334_1_115 (ec24948_3334_1_535 g)

@[reducible] noncomputable def ec24948_3334_1_600 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6553600000276917964500) ec24948_3334_1_579

@[reducible] noncomputable def ec24948_3334_1_603 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec24948_3334_1_67) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) ec24948_3334_1_67 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (ec24948_3334_1_532 g)

@[reducible] noncomputable def ec24948_3334_1_604 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45035996268736293342359322624000) ec24948_3334_1_576

@[reducible] noncomputable def ec24948_3334_1_605 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_3334_1_249 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.margin g) ec24948_3334_1_502

@[reducible] noncomputable def ec24948_3334_1_612 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (A : Real) ↦ ec24948_3334_1_174 (ec24948_3334_1_520 g a A) (ec24948_3334_1_82 T)

@[reducible] noncomputable def ec24948_3334_1_614 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1752) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1752) ec24948_3334_1_104) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1752) ec24948_3334_1_104 ec24948_3334_1_87 ec24948_3334_1_516

@[reducible] noncomputable def ec24948_3334_1_616 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6553600001276917964800) ec24948_3334_1_598

@[reducible] noncomputable def ec24948_3334_1_619 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6553600000276917964500) ec24948_3334_1_600

@[reducible] noncomputable def ec24948_3334_1_620 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec24948_3334_1_116) :=
  ec24948_3334_1_335 ec24948_3334_1_511

@[reducible] noncomputable def ec24948_3334_1_621 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) ec24948_3334_1_112) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) ec24948_3334_1_112 ec24948_3334_1_89 ec24948_3334_1_514

@[reducible] noncomputable def ec24948_3334_1_622 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45035996268736293342359322624000) ec24948_3334_1_604

@[reducible] noncomputable def ec24948_3334_1_624 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) ec24948_3334_1_113) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) ec24948_3334_1_113 ec24948_3334_1_86 ec24948_3334_1_512

@[reducible] noncomputable def ec24948_3334_1_627 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_3334_1_249 ec24948_3334_1_138 (ec24948_3334_1_464 g)

@[reducible] noncomputable def ec24948_3334_1_633 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6553600000276917964500) ec24948_3334_1_619

@[reducible] noncomputable def ec24948_3334_1_640 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_3334_1_174 ec24948_3334_1_138 (ec24948_3334_1_518 g)

@[reducible] noncomputable def ec24948_3334_1_643 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45035996268736293342359322624000) ec24948_3334_1_622

@[reducible] noncomputable def ec24948_3334_1_644 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6553600001276917964800) ec24948_3334_1_616

@[reducible] noncomputable def ec24948_3334_1_657 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1397256) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1397256) ec24948_3334_1_42) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1397256) ec24948_3334_1_42 (ec24948_3334_1_504 g) ec24948_3334_1_352

@[reducible] noncomputable def ec24948_3334_1_658 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6553600001276917964800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6553600001276917964800) ec24948_3334_1_55) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6553600001276917964800) ec24948_3334_1_55 (ec24948_3334_1_504 g) ec24948_3334_1_302

@[reducible] noncomputable def ec24948_3334_1_660 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6553600000276917964500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6553600000276917964500) ec24948_3334_1_24) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6553600000276917964500) ec24948_3334_1_24 (ec24948_3334_1_504 g) ec24948_3334_1_326

@[reducible] noncomputable def ec24948_3334_1_661 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec24948_3334_1_640 g)

@[reducible] noncomputable def ec24948_3334_1_662 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6553600001276917964800) ec24948_3334_1_644

@[reducible] noncomputable def ec24948_3334_1_663 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 673028) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 673028) ec24948_3334_1_54) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_3334_1_109 (ec24948_3334_1_504 g) ec24948_3334_1_338

@[reducible] noncomputable def ec24948_3334_1_665 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45035996268736293342359322624000) ec24948_3334_1_643

@[reducible] noncomputable def ec24948_3334_1_666 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6553600000276917964500) ec24948_3334_1_633

@[reducible] noncomputable def ec24948_3334_1_674 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec24948_3334_1_107 (ec24948_3334_1_603 g)

@[reducible] noncomputable def ec24948_3334_1_677 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec24948_3334_1_52) :=
  ec24948_3334_1_120 ec24948_3334_1_527 ec24948_3334_1_349

@[reducible] noncomputable def ec24948_3334_1_678 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45035996268736293342359322624000) ec24948_3334_1_665

@[reducible] noncomputable def ec24948_3334_1_679 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 45035996268736293342359322624000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45035996268736293342359322624000) ec24948_3334_1_45) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 45035996268736293342359322624000) ec24948_3334_1_45 ec24948_3334_1_527 ec24948_3334_1_313

@[reducible] noncomputable def ec24948_3334_1_683 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6553600001276917964800) ec24948_3334_1_662

@[reducible] noncomputable def ec24948_3334_1_684 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec24948_3334_1_23) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) ec24948_3334_1_23 ec24948_3334_1_527 ec24948_3334_1_305

@[reducible] noncomputable def ec24948_3334_1_685 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec24948_3334_1_74) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) ec24948_3334_1_74 ec24948_3334_1_527 ec24948_3334_1_357

@[reducible] noncomputable def ec24948_3334_1_686 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6400) (ec24948_3334_1_661 g)

@[reducible] noncomputable def ec24948_3334_1_687 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6553600000276917964500) ec24948_3334_1_666

@[reducible] noncomputable def ec24948_3334_1_689 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45035996268736293342359322624000) ec24948_3334_1_678

@[reducible] noncomputable def ec24948_3334_1_691 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (T : Nat) → Bool → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Row g T → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (b : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Row g T) ↦ @Finset.sum.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T) Real Real.instAddCommMonoid (ec24948_3334_1_434 g T) (ec24948_3334_1_487 g T a b)

@[reducible] noncomputable def ec24948_3334_1_692 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_3334_1_170 (ec24948_3334_1_405 g) ec24948_3334_1_502

@[reducible] noncomputable def ec24948_3334_1_693 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_3334_1_174 (ec24948_3334_1_605 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g)

@[reducible] noncomputable def ec24948_3334_1_694 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6553600001276917964800) ec24948_3334_1_683

@[reducible] noncomputable def ec24948_3334_1_697 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6553600000276917964500) ec24948_3334_1_687

@[reducible] noncomputable def ec24948_3334_1_701 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_3334_1_572 (ec24948_3334_1_421 g)

@[reducible] noncomputable def ec24948_3334_1_705 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec24948_3334_1_222 ec24948_3334_1_620

@[reducible] noncomputable def ec24948_3334_1_711 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1382920) ec24948_3334_1_192 ec24948_3334_1_624

@[reducible] noncomputable def ec24948_3334_1_713 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_3334_1_661 g) ec24948_3334_1_95

@[reducible] noncomputable def ec24948_3334_1_716 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ Real.exp (ec24948_3334_1_692 g)

@[reducible] noncomputable def ec24948_3334_1_718 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1752) ec24948_3334_1_163 ec24948_3334_1_614

@[reducible] noncomputable def ec24948_3334_1_719 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (A : Real) ↦ ec24948_3334_1_174 (ec24948_3334_1_612 g T a A) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g)

@[reducible] noncomputable def ec24948_3334_1_723 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6553600001276917964800) ec24948_3334_1_694

@[reducible] noncomputable def ec24948_3334_1_724 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_3334_1_174 (ec24948_3334_1_421 g) ec24948_3334_1_517

@[reducible] noncomputable def ec24948_3334_1_725 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (A : Real) ↦ Real.exp (ec24948_3334_1_719 g T a A)

@[reducible] noncomputable def ec24948_3334_1_726 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45035996268736293342359322624000) ec24948_3334_1_689

@[reducible] noncomputable def ec24948_3334_1_733 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_3334_1_382 (ec24948_3334_1_452 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) ec24948_3334_1_366)

@[reducible] noncomputable def ec24948_3334_1_734 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45035996268736293342359322624000) ec24948_3334_1_726

@[reducible] noncomputable def ec24948_3334_1_736 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_3334_1_382 (ec24948_3334_1_452 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) ec24948_3334_1_366)

@[reducible] noncomputable def ec24948_3334_1_738 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_3334_1_382 (ec24948_3334_1_452 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.margin g) ec24948_3334_1_366)

@[reducible] noncomputable def ec24948_3334_1_741 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_3334_1_382 (ec24948_3334_1_452 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g) ec24948_3334_1_366)

@[reducible] noncomputable def ec24948_3334_1_744 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) ec24948_3334_1_185) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) ec24948_3334_1_185 ec24948_3334_1_87 ec24948_3334_1_621

@[reducible] noncomputable def ec24948_3334_1_745 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_3334_1_84 (@instHMul.{0} Real (@MulZeroClass.toMul.{0} Real (@MulZeroOneClass.toMulZeroClass.{0} Real (@MonoidWithZero.toMulZeroOneClass.{0} Real (@GroupWithZero.toMonoidWithZero.{0} Real ec24948_3334_1_189))))) (ec24948_3334_1_523 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g)

@[reducible] noncomputable def ec24948_3334_1_748 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec24948_3334_1_382 (ec24948_3334_1_452 (ec24948_3334_1_36 g a) ec24948_3334_1_366)

@[reducible] noncomputable def ec24948_3334_1_751 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec24948_3334_1_125 ec24948_3334_1_685

@[reducible] noncomputable def ec24948_3334_1_752 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_3334_1_174 ec24948_3334_1_673 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g)

@[reducible] noncomputable def ec24948_3334_1_755 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec24948_3334_1_114 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec24948_3334_1_114) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) ec24948_3334_1_114 ec24948_3334_1_688

@[reducible] noncomputable def ec24948_3334_1_756 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_3334_1_563 g ec24948_3334_1_517

@[reducible] noncomputable def ec24948_3334_1_761 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 45035996268736293342359322624000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45035996268736293342359322624000) ec24948_3334_1_122) :=
  fun (A : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 45035996268736293342359322624000) ec24948_3334_1_122 A ec24948_3334_1_679

@[reducible] noncomputable def ec24948_3334_1_762 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ Real.exp (ec24948_3334_1_752 g)

@[reducible] noncomputable def ec24948_3334_1_766 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1397256) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1397256) ec24948_3334_1_108) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1397256) ec24948_3334_1_108 (ec24948_3334_1_90 g) (ec24948_3334_1_657 g)

@[reducible] noncomputable def ec24948_3334_1_776 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec24948_3334_1_116) :=
  ec24948_3334_1_335 ec24948_3334_1_677

@[reducible] noncomputable def ec24948_3334_1_777 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec24948_3334_1_762 g)

@[reducible] noncomputable def ec24948_3334_1_778 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_490 g a A (ec24948_3334_1_605 g)

@[reducible] noncomputable def ec24948_3334_1_780 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec24948_3334_1_102) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) ec24948_3334_1_102 ec24948_3334_1_86 ec24948_3334_1_684

@[reducible] noncomputable def ec24948_3334_1_795 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 673028) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 673028) ec24948_3334_1_54) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_3334_1_109 (ec24948_3334_1_661 g) ec24948_3334_1_338

@[reducible] noncomputable def ec24948_3334_1_806 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_3334_1_741 g ec24948_3334_1_223

@[reducible] noncomputable def ec24948_3334_1_807 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec24948_3334_1_33) :=
  ec24948_3334_1_124 ec24948_3334_1_668 ec24948_3334_1_303

@[reducible] noncomputable def ec24948_3334_1_808 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_3334_1_738 g ec24948_3334_1_223

@[reducible] noncomputable def ec24948_3334_1_809 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15866920) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15866920) ec24948_3334_1_133) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15866920) ec24948_3334_1_133 ec24948_3334_1_527 ec24948_3334_1_546

@[reducible] noncomputable def ec24948_3334_1_810 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_3334_1_733 g ec24948_3334_1_223

@[reducible] noncomputable def ec24948_3334_1_812 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_3334_1_741 g ec24948_3334_1_295

@[reducible] noncomputable def ec24948_3334_1_819 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_3334_1_736 g ec24948_3334_1_295

@[reducible] noncomputable def ec24948_3334_1_820 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_3334_1_733 g ec24948_3334_1_292

@[reducible] noncomputable def ec24948_3334_1_821 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_3334_1_733 g ec24948_3334_1_295

@[reducible] noncomputable def ec24948_3334_1_825 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_3334_1_733 g ec24948_3334_1_369

@[reducible] noncomputable def ec24948_3334_1_830 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_3334_1_733 g ec24948_3334_1_370

@[reducible] noncomputable def ec24948_3334_1_832 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_3334_1_382 (ec24948_3334_1_452 (ec24948_3334_1_421 g) ec24948_3334_1_366)

@[reducible] noncomputable def ec24948_3334_1_834 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_3334_1_738 g ec24948_3334_1_369

@[reducible] noncomputable def ec24948_3334_1_835 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec24948_3334_1_246 ec24948_3334_1_744

@[reducible] noncomputable def ec24948_3334_1_842 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_3334_1_741 g ec24948_3334_1_369

@[reducible] noncomputable def ec24948_3334_1_843 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_174 (ec24948_3334_1_778 g a A)

@[reducible] noncomputable def ec24948_3334_1_845 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_3334_1_741 g ec24948_3334_1_370

@[reducible] noncomputable def ec24948_3334_1_846 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_3334_1_733 g ec24948_3334_1_374

@[reducible] noncomputable def ec24948_3334_1_847 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_3334_1_738 g ec24948_3334_1_370

@[reducible] noncomputable def ec24948_3334_1_848 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_3334_1_736 g ec24948_3334_1_369

@[reducible] noncomputable def ec24948_3334_1_852 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec24948_3334_1_748 g a ec24948_3334_1_374

@[reducible] noncomputable def ec24948_3334_1_855 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec24948_3334_1_748 g a ec24948_3334_1_369

@[reducible] noncomputable def ec24948_3334_1_858 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 45035996268736293342359322624000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45035996268736293342359322624000) ec24948_3334_1_191) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (A : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 45035996268736293342359322624000) ec24948_3334_1_191 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (ec24948_3334_1_761 A)

@[reducible] noncomputable def ec24948_3334_1_859 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_3334_1_563 g ec24948_3334_1_628

@[reducible] noncomputable def ec24948_3334_1_863 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec24948_3334_1_222 ec24948_3334_1_776

@[reducible] noncomputable def ec24948_3334_1_872 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec24948_3334_1_168 ec24948_3334_1_780

@[reducible] noncomputable def ec24948_3334_1_880 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_843 g a A (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g)

@[reducible] noncomputable def ec24948_3334_1_892 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1397256) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1397256) ec24948_3334_1_171) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1397256) ec24948_3334_1_171 ec24948_3334_1_92 (ec24948_3334_1_766 g)

@[reducible] noncomputable def ec24948_3334_1_898 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (A : Real) ↦ ec24948_3334_1_843 g a A (ec24948_3334_1_82 T)

@[reducible] noncomputable def ec24948_3334_1_902 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec24948_3334_1_184 ec24948_3334_1_807

@[reducible] noncomputable def ec24948_3334_1_907 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_3334_1_526 T (ec24948_3334_1_693 g)

@[reducible] noncomputable def ec24948_3334_1_908 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_3334_1_249 (ec24948_3334_1_627 g) ec24948_3334_1_502

@[reducible] noncomputable def ec24948_3334_1_909 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_3334_1_382 (ec24948_3334_1_452 (ec24948_3334_1_495 g) ec24948_3334_1_366)

@[reducible] noncomputable def ec24948_3334_1_920 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_3334_1_174 (ec24948_3334_1_627 g) ec24948_3334_1_534

@[reducible] noncomputable def ec24948_3334_1_924 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec24948_3334_1_920 g)

@[reducible] noncomputable def ec24948_3334_1_926 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 34359738368) (ec24948_3334_1_920 g)

@[reducible] noncomputable def ec24948_3334_1_930 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6553600001276917964800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6553600001276917964800) ec24948_3334_1_121) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6553600001276917964800) ec24948_3334_1_121 ec24948_3334_1_527 (ec24948_3334_1_658 g)

@[reducible] noncomputable def ec24948_3334_1_934 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6553600000276917964500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6553600000276917964500) ec24948_3334_1_117) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6553600000276917964500) ec24948_3334_1_117 ec24948_3334_1_527 (ec24948_3334_1_660 g)

@[reducible] noncomputable def ec24948_3334_1_936 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 673028) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 673028) ec24948_3334_1_115) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_3334_1_599 g (ec24948_3334_1_663 g)

@[reducible] noncomputable def ec24948_3334_1_939 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_3334_1_924 g)

@[reducible] noncomputable def ec24948_3334_1_944 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec24948_3334_1_114) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_3334_1_755 (ec24948_3334_1_519 g)

@[reducible] noncomputable def ec24948_3334_1_946 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_3334_1_832 g ec24948_3334_1_293

@[reducible] noncomputable def ec24948_3334_1_950 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec24948_3334_1_114) :=
  ec24948_3334_1_755 ec24948_3334_1_510

@[reducible] noncomputable def ec24948_3334_1_951 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6400) (ec24948_3334_1_924 g)

@[reducible] noncomputable def ec24948_3334_1_954 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (A : Real) ↦ ec24948_3334_1_174 (ec24948_3334_1_898 g T a A)

@[reducible] noncomputable def ec24948_3334_1_956 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) (ec24948_3334_1_920 g) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec24948_3334_1_957 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_3334_1_909 g ec24948_3334_1_139

@[reducible] noncomputable def ec24948_3334_1_959 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_3334_1_832 g ec24948_3334_1_369

@[reducible] noncomputable def ec24948_3334_1_969 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_3334_1_832 g ec24948_3334_1_359

@[reducible] noncomputable def ec24948_3334_1_971 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_3334_1_832 g ec24948_3334_1_374

@[reducible] noncomputable def ec24948_3334_1_972 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_3334_1_939 g (ec24948_3334_1_93 g)

@[reducible] noncomputable def ec24948_3334_1_973 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_3334_1_411 (ec24948_3334_1_848 g)

@[reducible] noncomputable def ec24948_3334_1_974 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (A : Real) ↦ ec24948_3334_1_954 g T a A (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g)

@[reducible] noncomputable def ec24948_3334_1_975 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (A : Real) ↦ ec24948_3334_1_174 (ec24948_3334_1_880 g a A) (ec24948_3334_1_82 T)

@[reducible] noncomputable def ec24948_3334_1_976 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_3334_1_909 g ec24948_3334_1_223

@[reducible] noncomputable def ec24948_3334_1_977 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec24948_3334_1_411 (ec24948_3334_1_855 g a)

@[reducible] noncomputable def ec24948_3334_1_980 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_3334_1_174 (ec24948_3334_1_908 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g)

@[reducible] noncomputable def ec24948_3334_1_985 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_3334_1_170 (ec24948_3334_1_701 g) (ec24948_3334_1_529 g)

@[reducible] noncomputable def ec24948_3334_1_990 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 45035996268736293342359322624000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45035996268736293342359322624000) ec24948_3334_1_250) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 45035996268736293342359322624000) ec24948_3334_1_250 (ec24948_3334_1_36 g a) (ec24948_3334_1_858 g A)

@[reducible] noncomputable def ec24948_3334_1_994 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1397256) ec24948_3334_1_258 (ec24948_3334_1_892 g)

@[reducible] noncomputable def ec24948_3334_1_995 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_3334_1_909 g ec24948_3334_1_295

@[reducible] noncomputable def ec24948_3334_1_1004 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec24948_3334_1_980 g)

@[reducible] noncomputable def ec24948_3334_1_1012 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_3334_1_909 g ec24948_3334_1_369

@[reducible] noncomputable def ec24948_3334_1_1016 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_3334_1_278 (ec24948_3334_1_936 g)

@[reducible] noncomputable def ec24948_3334_1_1029 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec24948_3334_1_279 ec24948_3334_1_950

@[reducible] noncomputable def ec24948_3334_1_1032 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_572 (ec24948_3334_1_778 g a A)

@[reducible] noncomputable def ec24948_3334_1_1034 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_3334_1_279 (ec24948_3334_1_944 g)

@[reducible] noncomputable def ec24948_3334_1_1050 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6553600000276917964500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6553600000276917964500) ec24948_3334_1_181) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6553600000276917964500) ec24948_3334_1_181 (ec24948_3334_1_90 g) (ec24948_3334_1_934 g)

@[reducible] noncomputable def ec24948_3334_1_1051 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6553600001276917964800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6553600001276917964800) ec24948_3334_1_161) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6553600001276917964800) ec24948_3334_1_161 (ec24948_3334_1_90 g) (ec24948_3334_1_930 g)

@[reducible] noncomputable def ec24948_3334_1_1056 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_3334_1_411 (ec24948_3334_1_808 g) ec24948_3334_1_360

@[reducible] noncomputable def ec24948_3334_1_1059 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_490 g a A (ec24948_3334_1_908 g)

@[reducible] noncomputable def ec24948_3334_1_1060 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 71629200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 71629200) ec24948_3334_1_1) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 71629200) ec24948_3334_1_1 (ec24948_3334_1_924 g) ec24948_3334_1_341

@[reducible] noncomputable def ec24948_3334_1_1068 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_3334_1_411 (ec24948_3334_1_834 g) ec24948_3334_1_360

@[reducible] noncomputable def ec24948_3334_1_1069 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec24948_3334_1_1059 g a A)

@[reducible] noncomputable def ec24948_3334_1_1070 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_3334_1_973 g ec24948_3334_1_360

@[reducible] noncomputable def ec24948_3334_1_1071 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_3334_1_411 (ec24948_3334_1_842 g) ec24948_3334_1_360

@[reducible] noncomputable def ec24948_3334_1_1072 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 673028) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 673028) ec24948_3334_1_115) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_3334_1_599 g (ec24948_3334_1_795 g)

@[reducible] noncomputable def ec24948_3334_1_1073 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_3334_1_411 (ec24948_3334_1_969 g)

@[reducible] noncomputable def ec24948_3334_1_1074 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_3334_1_411 (ec24948_3334_1_825 g) ec24948_3334_1_360

@[reducible] noncomputable def ec24948_3334_1_1075 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_3334_1_411 (ec24948_3334_1_847 g) ec24948_3334_1_360

@[reducible] noncomputable def ec24948_3334_1_1083 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec24948_3334_1_977 g a ec24948_3334_1_360

@[reducible] noncomputable def ec24948_3334_1_1094 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_174 (ec24948_3334_1_1032 g a A) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g)

@[reducible] noncomputable def ec24948_3334_1_1112 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_3334_1_939 g ec24948_3334_1_541

@[reducible] noncomputable def ec24948_3334_1_1114 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_256 g (ec24948_3334_1_1059 g a A)

@[reducible] noncomputable def ec24948_3334_1_1119 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_3334_1_278 (ec24948_3334_1_1072 g)

@[reducible] noncomputable def ec24948_3334_1_1120 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6553600001276917964800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6553600001276917964800) ec24948_3334_1_247) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6553600001276917964800) ec24948_3334_1_247 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (ec24948_3334_1_1051 g)

@[reducible] noncomputable def ec24948_3334_1_1121 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec24948_3334_1_1114 g a A)

@[reducible] noncomputable def ec24948_3334_1_1126 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6553600000276917964500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6553600000276917964500) ec24948_3334_1_225) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6553600000276917964500) ec24948_3334_1_225 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (ec24948_3334_1_1050 g)

@[reducible] noncomputable def ec24948_3334_1_1141 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_272 g (ec24948_3334_1_1094 g a A)

@[reducible] noncomputable def ec24948_3334_1_1142 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_3334_1_1073 g ec24948_3334_1_360

@[reducible] noncomputable def ec24948_3334_1_1143 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_3334_1_411 (ec24948_3334_1_971 g) ec24948_3334_1_360

@[reducible] noncomputable def ec24948_3334_1_1144 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_3334_1_411 (ec24948_3334_1_959 g) ec24948_3334_1_360

@[reducible] noncomputable def ec24948_3334_1_1151 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (A : Real) ↦ ec24948_3334_1_732 A (ec24948_3334_1_812 g)

@[reducible] noncomputable def ec24948_3334_1_1152 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_3334_1_738 g (ec24948_3334_1_810 g)

@[reducible] noncomputable def ec24948_3334_1_1154 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (A : Real) ↦ ec24948_3334_1_732 A (ec24948_3334_1_820 g)

@[reducible] noncomputable def ec24948_3334_1_1156 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_3334_1_738 g (ec24948_3334_1_806 g)

@[reducible] noncomputable def ec24948_3334_1_1160 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_3334_1_738 g (ec24948_3334_1_812 g)

@[reducible] noncomputable def ec24948_3334_1_1161 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_3334_1_738 g (ec24948_3334_1_821 g)

@[reducible] noncomputable def ec24948_3334_1_1162 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (A : Real) ↦ ec24948_3334_1_732 A (ec24948_3334_1_842 g)

@[reducible] noncomputable def ec24948_3334_1_1163 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_3334_1_759 T (ec24948_3334_1_808 g)

@[reducible] noncomputable def ec24948_3334_1_1164 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (A : Real) ↦ ec24948_3334_1_732 A (ec24948_3334_1_825 g)

@[reducible] noncomputable def ec24948_3334_1_1166 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (A : Real) ↦ ec24948_3334_1_732 A (ec24948_3334_1_846 g)

@[reducible] noncomputable def ec24948_3334_1_1167 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec24948_3334_1_748 g a (ec24948_3334_1_812 g)

@[reducible] noncomputable def ec24948_3334_1_1168 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec24948_3334_1_748 g a (ec24948_3334_1_820 g)

@[reducible] noncomputable def ec24948_3334_1_1169 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_3334_1_411 (ec24948_3334_1_1012 g) ec24948_3334_1_360

@[reducible] noncomputable def ec24948_3334_1_1171 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_3334_1_738 g (ec24948_3334_1_830 g)

@[reducible] noncomputable def ec24948_3334_1_1173 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_3334_1_759 T (ec24948_3334_1_819 g)

@[reducible] noncomputable def ec24948_3334_1_1174 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_3334_1_738 g (ec24948_3334_1_842 g)

@[reducible] noncomputable def ec24948_3334_1_1176 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_3334_1_738 g (ec24948_3334_1_825 g)

@[reducible] noncomputable def ec24948_3334_1_1177 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_3334_1_738 g (ec24948_3334_1_845 g)

@[reducible] noncomputable def ec24948_3334_1_1181 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec24948_3334_1_748 g a (ec24948_3334_1_846 g)

@[reducible] noncomputable def ec24948_3334_1_1183 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec24948_3334_1_748 g a (ec24948_3334_1_825 g)

@[reducible] noncomputable def ec24948_3334_1_1185 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec24948_3334_1_748 g a (ec24948_3334_1_842 g)

@[reducible] noncomputable def ec24948_3334_1_1186 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_3334_1_759 T (ec24948_3334_1_848 g)

@[reducible] noncomputable def ec24948_3334_1_1189 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_3334_1_759 T (ec24948_3334_1_834 g)

@[reducible] noncomputable def ec24948_3334_1_1195 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_3334_1_759 T (ec24948_3334_1_855 g a)

@[reducible] noncomputable def ec24948_3334_1_1208 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec24948_3334_1_25) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec24948_3334_1_25 (ec24948_3334_1_640 g) (ec24948_3334_1_956 g)

@[reducible] noncomputable def ec24948_3334_1_1209 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_572 (ec24948_3334_1_1059 g a A)

@[reducible] noncomputable def ec24948_3334_1_1215 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6553600000276917964500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6553600000276917964500) ec24948_3334_1_340) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6553600000276917964500) ec24948_3334_1_340 ec24948_3334_1_92 (ec24948_3334_1_1126 g)

@[reducible] noncomputable def ec24948_3334_1_1217 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec24948_3334_1_1209 g a A)

@[reducible] noncomputable def ec24948_3334_1_1218 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6553600001276917964800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6553600001276917964800) ec24948_3334_1_347) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6553600001276917964800) ec24948_3334_1_347 ec24948_3334_1_92 (ec24948_3334_1_1120 g)

@[reducible] noncomputable def ec24948_3334_1_1225 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_3334_1_741 g (ec24948_3334_1_957 g)

@[reducible] noncomputable def ec24948_3334_1_1232 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (A : Real) ↦ ec24948_3334_1_411 (ec24948_3334_1_1166 g A)

@[reducible] noncomputable def ec24948_3334_1_1233 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (A : Real) ↦ ec24948_3334_1_954 g T a A (ec24948_3334_1_745 g)

@[reducible] noncomputable def ec24948_3334_1_1234 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (A : Real) ↦ ec24948_3334_1_411 (ec24948_3334_1_1164 g A)

@[reducible] noncomputable def ec24948_3334_1_1241 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_174 (ec24948_3334_1_1209 g a A)

@[reducible] noncomputable def ec24948_3334_1_1243 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec24948_3334_1_100 (ec24948_3334_1_1208 g)

@[reducible] noncomputable def ec24948_3334_1_1249 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec24948_3334_1_411 (ec24948_3334_1_1183 g a)

@[reducible] noncomputable def ec24948_3334_1_1250 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec24948_3334_1_411 (ec24948_3334_1_1181 g a)

@[reducible] noncomputable def ec24948_3334_1_1251 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_3334_1_741 g (ec24948_3334_1_976 g)

@[reducible] noncomputable def ec24948_3334_1_1252 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_3334_1_741 g (ec24948_3334_1_995 g)

@[reducible] noncomputable def ec24948_3334_1_1253 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (A : Real) ↦ ec24948_3334_1_526 T (ec24948_3334_1_1141 g a A)

@[reducible] noncomputable def ec24948_3334_1_1256 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1241 g a A (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g)

@[reducible] noncomputable def ec24948_3334_1_1257 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_3334_1_411 (ec24948_3334_1_1186 g T)

@[reducible] noncomputable def ec24948_3334_1_1259 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (A : Real) ↦ ec24948_3334_1_174 (ec24948_3334_1_975 g T a A) (ec24948_3334_1_692 g)

@[reducible] noncomputable def ec24948_3334_1_1260 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_3334_1_411 (ec24948_3334_1_1195 g T a)

@[reducible] noncomputable def ec24948_3334_1_1265 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec24948_3334_1_1256 g a A)

@[reducible] noncomputable def ec24948_3334_1_1267 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_3334_1_741 g (ec24948_3334_1_1012 g)

@[reducible] noncomputable def ec24948_3334_1_1271 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (ec24948_3334_1_1256 g a A)

@[reducible] noncomputable def ec24948_3334_1_1274 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1241 g a A ec24948_3334_1_138

@[reducible] noncomputable def ec24948_3334_1_1279 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 45035996268736293342359322624000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45035996268736293342359322624000) ec24948_3334_1_344) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 45035996268736293342359322624000) ec24948_3334_1_344 ec24948_3334_1_668 (ec24948_3334_1_990 g a A)

@[reducible] noncomputable def ec24948_3334_1_1280 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_3334_1_411 (ec24948_3334_1_1152 g) ec24948_3334_1_360

@[reducible] noncomputable def ec24948_3334_1_1281 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_3334_1_411 (ec24948_3334_1_1156 g) ec24948_3334_1_360

@[reducible] noncomputable def ec24948_3334_1_1283 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_3334_1_170 (ec24948_3334_1_985 g) (ec24948_3334_1_756 g)

@[reducible] noncomputable def ec24948_3334_1_1284 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 71629200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 71629200) ec24948_3334_1_111) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 71629200) ec24948_3334_1_111 (ec24948_3334_1_661 g) (ec24948_3334_1_1060 g)

@[reducible] noncomputable def ec24948_3334_1_1285 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (A : Real) ↦ ec24948_3334_1_1232 g A ec24948_3334_1_360

@[reducible] noncomputable def ec24948_3334_1_1286 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_272 g (ec24948_3334_1_1256 g a A)

@[reducible] noncomputable def ec24948_3334_1_1287 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_3334_1_411 (ec24948_3334_1_1163 g T) ec24948_3334_1_360

@[reducible] noncomputable def ec24948_3334_1_1290 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (A : Real) ↦ ec24948_3334_1_1234 g A ec24948_3334_1_360

@[reducible] noncomputable def ec24948_3334_1_1295 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_3334_1_411 (ec24948_3334_1_1176 g) ec24948_3334_1_360

@[reducible] noncomputable def ec24948_3334_1_1297 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec24948_3334_1_1249 g a ec24948_3334_1_360

@[reducible] noncomputable def ec24948_3334_1_1299 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec24948_3334_1_1286 g a A)

@[reducible] noncomputable def ec24948_3334_1_1300 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15866920) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15866920) ec24948_3334_1_177) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15866920) ec24948_3334_1_177 (ec24948_3334_1_924 g) ec24948_3334_1_809

@[reducible] noncomputable def ec24948_3334_1_1301 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec24948_3334_1_1250 g a ec24948_3334_1_360

@[reducible] noncomputable def ec24948_3334_1_1304 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_3334_1_1257 g T ec24948_3334_1_360

@[reducible] noncomputable def ec24948_3334_1_1306 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_3334_1_411 (ec24948_3334_1_1189 g T) ec24948_3334_1_360

@[reducible] noncomputable def ec24948_3334_1_1312 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_3334_1_832 g ec24948_3334_1_999

@[reducible] noncomputable def ec24948_3334_1_1313 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec24948_3334_1_1299 g a A)

@[reducible] noncomputable def ec24948_3334_1_1315 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_256 g (ec24948_3334_1_1274 g a A)

@[reducible] noncomputable def ec24948_3334_1_1317 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_3334_1_1260 g T a ec24948_3334_1_360

@[reducible] noncomputable def ec24948_3334_1_1319 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_3334_1_832 g ec24948_3334_1_1021

@[reducible] noncomputable def ec24948_3334_1_1325 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_3334_1_1286 g a A) ec24948_3334_1_198

@[reducible] noncomputable def ec24948_3334_1_1331 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (A : Real) ↦ ec24948_3334_1_170 (ec24948_3334_1_399 g T) (ec24948_3334_1_1259 g T a A)

@[reducible] noncomputable def ec24948_3334_1_1332 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 71629200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 71629200) ec24948_3334_1_162) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 71629200) ec24948_3334_1_162 ec24948_3334_1_95 (ec24948_3334_1_1284 g)

@[reducible] noncomputable def ec24948_3334_1_1334 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (A : Real) ↦ Real.exp (ec24948_3334_1_1331 g T a A)

@[reducible] noncomputable def ec24948_3334_1_1340 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 15866920) ec24948_3334_1_235 (ec24948_3334_1_1300 g)

@[reducible] noncomputable def ec24948_3334_1_1345 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 45035996268736293342359322624000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45035996268736293342359322624000) ec24948_3334_1_385) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 45035996268736293342359322624000) ec24948_3334_1_385 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (ec24948_3334_1_1279 g a A)

@[reducible] noncomputable def ec24948_3334_1_1363 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_3334_1_411 (ec24948_3334_1_1267 g) ec24948_3334_1_360

@[reducible] noncomputable def ec24948_3334_1_1366 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_3334_1_759 T (ec24948_3334_1_1156 g)

@[reducible] noncomputable def ec24948_3334_1_1367 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (A : Real) ↦ ec24948_3334_1_759 T (ec24948_3334_1_1154 g A)

@[reducible] noncomputable def ec24948_3334_1_1368 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (A : Real) ↦ ec24948_3334_1_759 T (ec24948_3334_1_1151 g A)

@[reducible] noncomputable def ec24948_3334_1_1369 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_3334_1_759 T (ec24948_3334_1_1152 g)

@[reducible] noncomputable def ec24948_3334_1_1370 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_3334_1_759 T (ec24948_3334_1_1160 g)

@[reducible] noncomputable def ec24948_3334_1_1375 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_3334_1_759 T (ec24948_3334_1_1161 g)

@[reducible] noncomputable def ec24948_3334_1_1376 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (A : Real) ↦ ec24948_3334_1_386 (ec24948_3334_1_907 g T) (ec24948_3334_1_974 g T a A)

@[reducible] noncomputable def ec24948_3334_1_1378 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_3334_1_759 T (ec24948_3334_1_1167 g a)

@[reducible] noncomputable def ec24948_3334_1_1380 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (A : Real) ↦ ec24948_3334_1_759 T (ec24948_3334_1_1164 g A)

@[reducible] noncomputable def ec24948_3334_1_1381 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (A : Real) ↦ ec24948_3334_1_759 T (ec24948_3334_1_1162 g A)

@[reducible] noncomputable def ec24948_3334_1_1382 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (A : Real) ↦ ec24948_3334_1_759 T (ec24948_3334_1_1166 g A)

@[reducible] noncomputable def ec24948_3334_1_1383 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_3334_1_759 T (ec24948_3334_1_1168 g a)

@[reducible] noncomputable def ec24948_3334_1_1385 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_3334_1_759 T (ec24948_3334_1_1171 g)

@[reducible] noncomputable def ec24948_3334_1_1386 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_3334_1_759 T (ec24948_3334_1_1174 g)

@[reducible] noncomputable def ec24948_3334_1_1387 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_3334_1_759 T (ec24948_3334_1_1176 g)

@[reducible] noncomputable def ec24948_3334_1_1389 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_3334_1_759 T (ec24948_3334_1_1177 g)

@[reducible] noncomputable def ec24948_3334_1_1394 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_3334_1_759 T (ec24948_3334_1_1183 g a)

@[reducible] noncomputable def ec24948_3334_1_1395 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_3334_1_759 T (ec24948_3334_1_1185 g a)

@[reducible] noncomputable def ec24948_3334_1_1397 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_3334_1_759 T (ec24948_3334_1_1181 g a)

@[reducible] noncomputable def ec24948_3334_1_1404 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 71629200) ec24948_3334_1_231 (ec24948_3334_1_1332 g)

@[reducible] noncomputable def ec24948_3334_1_1407 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec24948_3334_1_977 g a (ec24948_3334_1_1056 g)

@[reducible] noncomputable def ec24948_3334_1_1418 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_966 A (ec24948_3334_1_1083 g a)

@[reducible] noncomputable def ec24948_3334_1_1420 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec24948_3334_1_411 (ec24948_3334_1_852 g a) (ec24948_3334_1_1075 g)

@[reducible] noncomputable def ec24948_3334_1_1421 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec24948_3334_1_977 g a (ec24948_3334_1_1068 g)

@[reducible] noncomputable def ec24948_3334_1_1430 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_3334_1_411 (ec24948_3334_1_1312 g) ec24948_3334_1_360

@[reducible] noncomputable def ec24948_3334_1_1432 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_3334_1_733 g (ec24948_3334_1_1225 g)

@[reducible] noncomputable def ec24948_3334_1_1438 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_3334_1_411 (ec24948_3334_1_1319 g) ec24948_3334_1_360

@[reducible] noncomputable def ec24948_3334_1_1441 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (A : Real) ↦ ec24948_3334_1_411 (ec24948_3334_1_1381 g T A)

@[reducible] noncomputable def ec24948_3334_1_1442 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 45035996268736293342359322624000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45035996268736293342359322624000) ec24948_3334_1_443) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 45035996268736293342359322624000) ec24948_3334_1_443 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (ec24948_3334_1_1345 g a A)

@[reducible] noncomputable def ec24948_3334_1_1443 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_3334_1_733 g (ec24948_3334_1_1251 g)

@[reducible] noncomputable def ec24948_3334_1_1444 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (A : Real) ↦ ec24948_3334_1_411 (ec24948_3334_1_1382 g T A)

@[reducible] noncomputable def ec24948_3334_1_1446 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (A : Real) ↦ ec24948_3334_1_411 (ec24948_3334_1_1380 g T A)

@[reducible] noncomputable def ec24948_3334_1_1447 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_3334_1_411 (ec24948_3334_1_1387 g T)

@[reducible] noncomputable def ec24948_3334_1_1450 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_3334_1_411 (ec24948_3334_1_1385 g T)

@[reducible] noncomputable def ec24948_3334_1_1452 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_3334_1_733 g (ec24948_3334_1_1252 g)

@[reducible] noncomputable def ec24948_3334_1_1453 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_3334_1_411 (ec24948_3334_1_1397 g T a)

@[reducible] noncomputable def ec24948_3334_1_1454 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6553600001276917964800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6553600001276917964800) ec24948_3334_1_378) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6553600001276917964800) ec24948_3334_1_378 ec24948_3334_1_668 (ec24948_3334_1_1218 g)

@[reducible] noncomputable def ec24948_3334_1_1456 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6553600000276917964500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6553600000276917964500) ec24948_3334_1_391) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6553600000276917964500) ec24948_3334_1_391 ec24948_3334_1_668 (ec24948_3334_1_1215 g)

@[reducible] noncomputable def ec24948_3334_1_1457 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_3334_1_411 (ec24948_3334_1_1394 g T a)

@[reducible] noncomputable def ec24948_3334_1_1459 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_3334_1_411 (ec24948_3334_1_1395 g T a)

@[reducible] noncomputable def ec24948_3334_1_1462 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_3334_1_733 g (ec24948_3334_1_1267 g)

@[reducible] noncomputable def ec24948_3334_1_1480 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_3334_1_411 (ec24948_3334_1_1366 g T) ec24948_3334_1_360

@[reducible] noncomputable def ec24948_3334_1_1482 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_3334_1_411 (ec24948_3334_1_1369 g T) ec24948_3334_1_360

@[reducible] noncomputable def ec24948_3334_1_1484 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_3334_1_551 (ec24948_3334_1_1363 g)

@[reducible] noncomputable def ec24948_3334_1_1485 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_3334_1_411 (ec24948_3334_1_1370 g T) ec24948_3334_1_360

@[reducible] noncomputable def ec24948_3334_1_1487 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (A : Real) ↦ ec24948_3334_1_1446 g T A ec24948_3334_1_360

@[reducible] noncomputable def ec24948_3334_1_1491 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (A : Real) ↦ ec24948_3334_1_1441 g T A ec24948_3334_1_360

@[reducible] noncomputable def ec24948_3334_1_1497 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_3334_1_411 (ec24948_3334_1_1389 g T) ec24948_3334_1_360

@[reducible] noncomputable def ec24948_3334_1_1499 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_3334_1_1447 g T ec24948_3334_1_360

@[reducible] noncomputable def ec24948_3334_1_1502 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_3334_1_411 (ec24948_3334_1_1386 g T) ec24948_3334_1_360

@[reducible] noncomputable def ec24948_3334_1_1503 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_3334_1_1457 g T a ec24948_3334_1_360

@[reducible] noncomputable def ec24948_3334_1_1506 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_3334_1_1459 g T a ec24948_3334_1_360

@[reducible] noncomputable def ec24948_3334_1_1519 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6553600000276917964500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6553600000276917964500) ec24948_3334_1_444) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6553600000276917964500) ec24948_3334_1_444 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (ec24948_3334_1_1456 g)

@[reducible] noncomputable def ec24948_3334_1_1521 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 45035996268736293342359322624000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45035996268736293342359322624000) ec24948_3334_1_473) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 45035996268736293342359322624000) ec24948_3334_1_473 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) (ec24948_3334_1_1442 g a A)

@[reducible] noncomputable def ec24948_3334_1_1525 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_3334_1_411 (ec24948_3334_1_1462 g) ec24948_3334_1_360

@[reducible] noncomputable def ec24948_3334_1_1538 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_3334_1_738 g (ec24948_3334_1_1432 g)

@[reducible] noncomputable def ec24948_3334_1_1545 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6553600000276917964500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6553600000276917964500) ec24948_3334_1_472) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6553600000276917964500) ec24948_3334_1_472 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (ec24948_3334_1_1519 g)

@[reducible] noncomputable def ec24948_3334_1_1547 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (A : Real) ↦ ec24948_3334_1_732 A (ec24948_3334_1_1452 g)

@[reducible] noncomputable def ec24948_3334_1_1548 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_3334_1_738 g (ec24948_3334_1_1443 g)

@[reducible] noncomputable def ec24948_3334_1_1550 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (A : Real) ↦ ec24948_3334_1_732 A (ec24948_3334_1_1462 g)

@[reducible] noncomputable def ec24948_3334_1_1552 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec24948_3334_1_748 g a (ec24948_3334_1_1452 g)

@[reducible] noncomputable def ec24948_3334_1_1553 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec24948_3334_1_748 g a (ec24948_3334_1_1462 g)

@[reducible] noncomputable def ec24948_3334_1_1566 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_966 A (ec24948_3334_1_1407 g a)

@[reducible] noncomputable def ec24948_3334_1_1569 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_411 (ec24948_3334_1_822 A) (ec24948_3334_1_1420 g a)

@[reducible] noncomputable def ec24948_3334_1_1570 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_966 A (ec24948_3334_1_1421 g a)

@[reducible] noncomputable def ec24948_3334_1_1573 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6553600000276917964500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6553600000276917964500) ec24948_3334_1_499) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6553600000276917964500) ec24948_3334_1_499 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) (ec24948_3334_1_1545 g)

@[reducible] noncomputable def ec24948_3334_1_1581 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_3334_1_411 (ec24948_3334_1_946 g) (ec24948_3334_1_1430 g)

@[reducible] noncomputable def ec24948_3334_1_1584 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec24948_3334_1_1249 g a (ec24948_3334_1_1280 g)

@[reducible] noncomputable def ec24948_3334_1_1585 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_3334_1_1073 g (ec24948_3334_1_1438 g)

@[reducible] noncomputable def ec24948_3334_1_1586 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec24948_3334_1_1250 g a (ec24948_3334_1_1295 g)

@[reducible] noncomputable def ec24948_3334_1_1588 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_3334_1_1260 g T a (ec24948_3334_1_1287 g T)

@[reducible] noncomputable def ec24948_3334_1_1589 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (A : Real) ↦ ec24948_3334_1_386 (ec24948_3334_1_1253 g T a A) (ec24948_3334_1_1233 g T a A)

@[reducible] noncomputable def ec24948_3334_1_1590 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_3334_1_1260 g T a (ec24948_3334_1_1306 g T)

@[reducible] noncomputable def ec24948_3334_1_1593 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_3334_1_759 T (ec24948_3334_1_1538 g)

@[reducible] noncomputable def ec24948_3334_1_1597 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (A : Real) ↦ ec24948_3334_1_759 T (ec24948_3334_1_1547 g A)

@[reducible] noncomputable def ec24948_3334_1_1598 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_3334_1_759 T (ec24948_3334_1_1548 g)

@[reducible] noncomputable def ec24948_3334_1_1600 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_3334_1_759 T (ec24948_3334_1_1552 g a)

@[reducible] noncomputable def ec24948_3334_1_1601 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (A : Real) ↦ ec24948_3334_1_759 T (ec24948_3334_1_1550 g A)

@[reducible] noncomputable def ec24948_3334_1_1602 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 45035996268736293342359322624000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45035996268736293342359322624000) ec24948_3334_1_496) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 45035996268736293342359322624000) ec24948_3334_1_496 (ec24948_3334_1_777 g) (ec24948_3334_1_1521 g a A)

@[reducible] noncomputable def ec24948_3334_1_1605 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_3334_1_759 T (ec24948_3334_1_1553 g a)

@[reducible] noncomputable def ec24948_3334_1_1613 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_3334_1_411 (ec24948_3334_1_1598 g T)

@[reducible] noncomputable def ec24948_3334_1_1616 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (A : Real) ↦ ec24948_3334_1_411 (ec24948_3334_1_1601 g T A)

@[reducible] noncomputable def ec24948_3334_1_1617 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_3334_1_411 (ec24948_3334_1_1605 g T a)

@[reducible] noncomputable def ec24948_3334_1_1618 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6553600001276917964800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6553600001276917964800) ec24948_3334_1_447) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6553600001276917964800) ec24948_3334_1_447 (ec24948_3334_1_1114 g a A) (ec24948_3334_1_1454 g)

@[reducible] noncomputable def ec24948_3334_1_1623 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_3334_1_1613 g T ec24948_3334_1_360

@[reducible] noncomputable def ec24948_3334_1_1625 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (A : Real) ↦ ec24948_3334_1_1616 g T A ec24948_3334_1_360

@[reducible] noncomputable def ec24948_3334_1_1629 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_3334_1_1617 g T a ec24948_3334_1_360

@[reducible] noncomputable def ec24948_3334_1_1638 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6553600001276917964800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6553600001276917964800) ec24948_3334_1_459) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6553600001276917964800) ec24948_3334_1_459 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (ec24948_3334_1_1618 g a A)

@[reducible] noncomputable def ec24948_3334_1_1641 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (A : Real) ↦ ec24948_3334_1_386 (ec24948_3334_1_1331 g T a A) (ec24948_3334_1_1376 g T a A)

@[reducible] noncomputable def ec24948_3334_1_1642 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (A : Real) ↦ ec24948_3334_1_386 (ec24948_3334_1_719 g T a A) (ec24948_3334_1_1589 g T a A)

@[reducible] noncomputable def ec24948_3334_1_1652 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6553600001276917964800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6553600001276917964800) ec24948_3334_1_506) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6553600001276917964800) ec24948_3334_1_506 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (ec24948_3334_1_1638 g a A)

@[reducible] noncomputable def ec24948_3334_1_1659 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 45035996268736293342359322624000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45035996268736293342359322624000) ec24948_3334_1_528) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 45035996268736293342359322624000) ec24948_3334_1_528 (ec24948_3334_1_752 g) (ec24948_3334_1_1602 g a A)

@[reducible] noncomputable def ec24948_3334_1_1664 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_3334_1_1457 g T a (ec24948_3334_1_1482 g T)

@[reducible] noncomputable def ec24948_3334_1_1665 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_3334_1_1459 g T a (ec24948_3334_1_1480 g T)

@[reducible] noncomputable def ec24948_3334_1_1667 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_3334_1_1459 g T a (ec24948_3334_1_1497 g T)

@[reducible] noncomputable def ec24948_3334_1_1668 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_3334_1_1459 g T a (ec24948_3334_1_1502 g T)

@[reducible] noncomputable def ec24948_3334_1_1669 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_3334_1_1453 g T a (ec24948_3334_1_1499 g T)

@[reducible] noncomputable def ec24948_3334_1_1672 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6553600001276917964800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6553600001276917964800) ec24948_3334_1_524) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6553600001276917964800) ec24948_3334_1_524 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) (ec24948_3334_1_1652 g a A)

@[reducible] noncomputable def ec24948_3334_1_1678 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1234 g A (ec24948_3334_1_1584 g a)

@[reducible] noncomputable def ec24948_3334_1_1680 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1232 g A (ec24948_3334_1_1586 g a)

@[reducible] noncomputable def ec24948_3334_1_1681 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (A : Real) ↦ ec24948_3334_1_1246 T A (ec24948_3334_1_1588 g T a)

@[reducible] noncomputable def ec24948_3334_1_1683 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (A : Real) ↦ ec24948_3334_1_1246 T A (ec24948_3334_1_1590 g T a)

@[reducible] noncomputable def ec24948_3334_1_1685 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6553600000276917964500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6553600000276917964500) ec24948_3334_1_525) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6553600000276917964500) ec24948_3334_1_525 (ec24948_3334_1_1286 g a A) (ec24948_3334_1_1573 g)

@[reducible] noncomputable def ec24948_3334_1_1695 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 45035996268736293342359322624000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45035996268736293342359322624000) ec24948_3334_1_540) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 45035996268736293342359322624000) ec24948_3334_1_540 (ec24948_3334_1_920 g) (ec24948_3334_1_1659 g a A)

@[reducible] noncomputable def ec24948_3334_1_1699 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_973 g (ec24948_3334_1_1680 g a A)

@[reducible] noncomputable def ec24948_3334_1_1702 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_3334_1_411 (ec24948_3334_1_1593 g T) (ec24948_3334_1_1485 g T)

@[reducible] noncomputable def ec24948_3334_1_1704 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_3334_1_1613 g T (ec24948_3334_1_1502 g T)

@[reducible] noncomputable def ec24948_3334_1_1705 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_3334_1_1450 g T (ec24948_3334_1_1623 g T)

@[reducible] noncomputable def ec24948_3334_1_1707 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_3334_1_1613 g T (ec24948_3334_1_1497 g T)

@[reducible] noncomputable def ec24948_3334_1_1708 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_3334_1_1447 g T (ec24948_3334_1_1623 g T)

@[reducible] noncomputable def ec24948_3334_1_1709 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (A : Real) ↦ ec24948_3334_1_1444 g T A (ec24948_3334_1_1625 g T A)

@[reducible] noncomputable def ec24948_3334_1_1711 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_3334_1_1453 g T a (ec24948_3334_1_1629 g T a)

@[reducible] noncomputable def ec24948_3334_1_1713 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6553600000276917964500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6553600000276917964500) ec24948_3334_1_543) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6553600000276917964500) ec24948_3334_1_543 (ec24948_3334_1_777 g) (ec24948_3334_1_1685 g a A)

@[reducible] noncomputable def ec24948_3334_1_1719 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6553600001276917964800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6553600001276917964800) ec24948_3334_1_539) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6553600001276917964800) ec24948_3334_1_539 (ec24948_3334_1_1286 g a A) (ec24948_3334_1_1672 g a A)

@[reducible] noncomputable def ec24948_3334_1_1720 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (A : Real) ↦ ec24948_3334_1_1446 g T A (ec24948_3334_1_1664 g T a)

@[reducible] noncomputable def ec24948_3334_1_1721 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (A : Real) ↦ ec24948_3334_1_1441 g T A (ec24948_3334_1_1665 g T a)

@[reducible] noncomputable def ec24948_3334_1_1722 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (A : Real) ↦ ec24948_3334_1_1444 g T A (ec24948_3334_1_1669 g T a)

@[reducible] noncomputable def ec24948_3334_1_1723 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (A : Real) ↦ ec24948_3334_1_1441 g T A (ec24948_3334_1_1668 g T a)

@[reducible] noncomputable def ec24948_3334_1_1725 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (A : Real) ↦ ec24948_3334_1_1441 g T A (ec24948_3334_1_1667 g T a)

@[reducible] noncomputable def ec24948_3334_1_1728 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 45035996268736293342359322624000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45035996268736293342359322624000) ec24948_3334_1_553) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 45035996268736293342359322624000) ec24948_3334_1_553 (ec24948_3334_1_1004 g) (ec24948_3334_1_1695 g a A)

@[reducible] noncomputable def ec24948_3334_1_1729 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6553600000276917964500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6553600000276917964500) ec24948_3334_1_571) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6553600000276917964500) ec24948_3334_1_571 (ec24948_3334_1_752 g) (ec24948_3334_1_1713 g a A)

@[reducible] noncomputable def ec24948_3334_1_1732 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_3334_1_1617 g T a (ec24948_3334_1_1623 g T)

@[reducible] noncomputable def ec24948_3334_1_1737 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6553600001276917964800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6553600001276917964800) ec24948_3334_1_562) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6553600001276917964800) ec24948_3334_1_562 (ec24948_3334_1_777 g) (ec24948_3334_1_1719 g a A)

@[reducible] noncomputable def ec24948_3334_1_1742 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_3334_1_411 (ec24948_3334_1_1375 g T) (ec24948_3334_1_1702 g T)

@[reducible] noncomputable def ec24948_3334_1_1746 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_3334_1_1447 g T (ec24948_3334_1_1704 g T)

@[reducible] noncomputable def ec24948_3334_1_1747 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_3334_1_1450 g T (ec24948_3334_1_1707 g T)

@[reducible] noncomputable def ec24948_3334_1_1749 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 45035996268736293342359322624000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45035996268736293342359322624000) ec24948_3334_1_576) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 45035996268736293342359322624000) ec24948_3334_1_576 (ec24948_3334_1_924 g) (ec24948_3334_1_1728 g a A)

@[reducible] noncomputable def ec24948_3334_1_1750 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (A : Real) ↦ ec24948_3334_1_1257 g T (ec24948_3334_1_1722 g T a A)

@[reducible] noncomputable def ec24948_3334_1_1757 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6553600000276917964500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6553600000276917964500) ec24948_3334_1_579) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6553600000276917964500) ec24948_3334_1_579 (ec24948_3334_1_1004 g) (ec24948_3334_1_1729 g a A)

@[reducible] noncomputable def ec24948_3334_1_1760 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 45035996268736293342359322624000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45035996268736293342359322624000) ec24948_3334_1_604) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 45035996268736293342359322624000) ec24948_3334_1_604 (ec24948_3334_1_93 g) (ec24948_3334_1_1749 g a A)

@[reducible] noncomputable def ec24948_3334_1_1761 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6553600001276917964800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6553600001276917964800) ec24948_3334_1_577) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6553600001276917964800) ec24948_3334_1_577 (ec24948_3334_1_752 g) (ec24948_3334_1_1737 g a A)

@[reducible] noncomputable def ec24948_3334_1_1766 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_3334_1_1617 g T a (ec24948_3334_1_1705 g T)

@[reducible] noncomputable def ec24948_3334_1_1767 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_3334_1_1617 g T a (ec24948_3334_1_1708 g T)

@[reducible] noncomputable def ec24948_3334_1_1769 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 45035996268736293342359322624000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45035996268736293342359322624000) ec24948_3334_1_622) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 45035996268736293342359322624000) ec24948_3334_1_622 (ec24948_3334_1_661 g) (ec24948_3334_1_1760 g a A)

@[reducible] noncomputable def ec24948_3334_1_1772 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6553600000276917964500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6553600000276917964500) ec24948_3334_1_600) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6553600000276917964500) ec24948_3334_1_600 (ec24948_3334_1_924 g) (ec24948_3334_1_1757 g a A)

@[reducible] noncomputable def ec24948_3334_1_1774 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_3334_1_411 (ec24948_3334_1_1378 g T a) (ec24948_3334_1_1742 g T)

@[reducible] noncomputable def ec24948_3334_1_1775 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6553600001276917964800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6553600001276917964800) ec24948_3334_1_598) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6553600001276917964800) ec24948_3334_1_598 (ec24948_3334_1_1004 g) (ec24948_3334_1_1761 g a A)

@[reducible] noncomputable def ec24948_3334_1_1776 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 45035996268736293342359322624000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45035996268736293342359322624000) ec24948_3334_1_643) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 45035996268736293342359322624000) ec24948_3334_1_643 ec24948_3334_1_95 (ec24948_3334_1_1769 g a A)

@[reducible] noncomputable def ec24948_3334_1_1778 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_3334_1_1459 g T a (ec24948_3334_1_1747 g T)

@[reducible] noncomputable def ec24948_3334_1_1779 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_3334_1_1459 g T a (ec24948_3334_1_1746 g T)

@[reducible] noncomputable def ec24948_3334_1_1780 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6553600000276917964500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6553600000276917964500) ec24948_3334_1_619) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6553600000276917964500) ec24948_3334_1_619 (ec24948_3334_1_93 g) (ec24948_3334_1_1772 g a A)

@[reducible] noncomputable def ec24948_3334_1_1787 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (A : Real) ↦ ec24948_3334_1_1616 g T A (ec24948_3334_1_1732 g T a)

@[reducible] noncomputable def ec24948_3334_1_1791 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6553600001276917964800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6553600001276917964800) ec24948_3334_1_616) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6553600001276917964800) ec24948_3334_1_616 (ec24948_3334_1_924 g) (ec24948_3334_1_1775 g a A)

@[reducible] noncomputable def ec24948_3334_1_1792 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_3334_1_1453 g T a (ec24948_3334_1_1767 g T a)

@[reducible] noncomputable def ec24948_3334_1_1793 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_3334_1_1453 g T a (ec24948_3334_1_1766 g T a)

@[reducible] noncomputable def ec24948_3334_1_1794 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6553600001276917964800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6553600001276917964800) ec24948_3334_1_644) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6553600001276917964800) ec24948_3334_1_644 (ec24948_3334_1_93 g) (ec24948_3334_1_1791 g a A)

@[reducible] noncomputable def ec24948_3334_1_1797 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 45035996268736293342359322624000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45035996268736293342359322624000) ec24948_3334_1_665) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 45035996268736293342359322624000) ec24948_3334_1_665 (ec24948_3334_1_1265 g a A) (ec24948_3334_1_1776 g a A)

@[reducible] noncomputable def ec24948_3334_1_1798 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6553600000276917964500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6553600000276917964500) ec24948_3334_1_633) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6553600000276917964500) ec24948_3334_1_633 (ec24948_3334_1_1256 g a A) (ec24948_3334_1_1780 g a A)

@[reducible] noncomputable def ec24948_3334_1_1805 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6553600000276917964500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6553600000276917964500) ec24948_3334_1_666) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6553600000276917964500) ec24948_3334_1_666 (ec24948_3334_1_661 g) (ec24948_3334_1_1798 g a A)

@[reducible] noncomputable def ec24948_3334_1_1807 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_3334_1_411 (ec24948_3334_1_1600 g T a) (ec24948_3334_1_1774 g T a)

@[reducible] noncomputable def ec24948_3334_1_1810 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_3334_1_1617 g T a (ec24948_3334_1_1779 g T a)

@[reducible] noncomputable def ec24948_3334_1_1811 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_3334_1_1617 g T a (ec24948_3334_1_1778 g T a)

@[reducible] noncomputable def ec24948_3334_1_1812 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6553600000276917964500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6553600000276917964500) ec24948_3334_1_687) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6553600000276917964500) ec24948_3334_1_687 ec24948_3334_1_95 (ec24948_3334_1_1805 g a A)

@[reducible] noncomputable def ec24948_3334_1_1813 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6553600001276917964800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6553600001276917964800) ec24948_3334_1_662) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6553600001276917964800) ec24948_3334_1_662 (ec24948_3334_1_1256 g a A) (ec24948_3334_1_1794 g a A)

@[reducible] noncomputable def ec24948_3334_1_1814 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 45035996268736293342359322624000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45035996268736293342359322624000) ec24948_3334_1_678) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 45035996268736293342359322624000) ec24948_3334_1_678 (ec24948_3334_1_1217 g a A) (ec24948_3334_1_1797 g a A)

@[reducible] noncomputable def ec24948_3334_1_1816 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6553600000276917964500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6553600000276917964500) ec24948_3334_1_697) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6553600000276917964500) ec24948_3334_1_697 (ec24948_3334_1_535 g) (ec24948_3334_1_1812 g a A)

@[reducible] noncomputable def ec24948_3334_1_1817 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 45035996268736293342359322624000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45035996268736293342359322624000) ec24948_3334_1_689) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 45035996268736293342359322624000) ec24948_3334_1_689 (ec24948_3334_1_85 g) (ec24948_3334_1_1814 g a A)

@[reducible] noncomputable def ec24948_3334_1_1818 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6553600001276917964800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6553600001276917964800) ec24948_3334_1_683) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6553600001276917964800) ec24948_3334_1_683 (ec24948_3334_1_661 g) (ec24948_3334_1_1813 g a A)

@[reducible] noncomputable def ec24948_3334_1_1819 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (A : Real) ↦ ec24948_3334_1_1616 g T A (ec24948_3334_1_1793 g T a)

@[reducible] noncomputable def ec24948_3334_1_1820 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (A : Real) ↦ ec24948_3334_1_1616 g T A (ec24948_3334_1_1792 g T a)

@[reducible] noncomputable def ec24948_3334_1_1821 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6553600001276917964800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6553600001276917964800) ec24948_3334_1_694) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6553600001276917964800) ec24948_3334_1_694 ec24948_3334_1_95 (ec24948_3334_1_1818 g a A)

@[reducible] noncomputable def ec24948_3334_1_1822 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 45035996268736293342359322624000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45035996268736293342359322624000) ec24948_3334_1_726) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 45035996268736293342359322624000) ec24948_3334_1_726 (ec24948_3334_1_535 g) (ec24948_3334_1_1817 g a A)

@[reducible] noncomputable def ec24948_3334_1_1823 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_3334_1_411 (ec24948_3334_1_1383 g T a) (ec24948_3334_1_1807 g T a)

@[reducible] noncomputable def ec24948_3334_1_1824 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_3334_1_1453 g T a (ec24948_3334_1_1811 g T a)

@[reducible] noncomputable def ec24948_3334_1_1825 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_3334_1_1453 g T a (ec24948_3334_1_1810 g T a)

@[reducible] noncomputable def ec24948_3334_1_1828 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 45035996268736293342359322624000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45035996268736293342359322624000) ec24948_3334_1_734) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 45035996268736293342359322624000) ec24948_3334_1_734 ec24948_3334_1_87 (ec24948_3334_1_1822 g a A)

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
end
end


