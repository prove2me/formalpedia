-- Prove2me | Definitions.hex_e2.hex_61.Def_OAIQ844VE410
-- name    : OAIQ844VE410
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T22:29:58.144881+00:00
-- url     : https://prove2.me/theorems/e261b988-e5f6-5ca4-b28a-f49f1773cdba
-- title:
--   Definitions bundle OAIQ844VE410 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 414 declarations of OpenAI's Lean: 173 definitions and 241 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_1`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_10`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_13`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_137`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_18`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_19`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_21`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_25`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_27`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_28`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_3`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_40`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_41`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_42`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_43`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_44`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_45`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_46`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_47`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_51`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_53`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_55`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_56`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_60`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_64`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_7`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_75`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_8`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_80`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_85`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_93`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec69537_1574_1_105`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec69537_1574_1_111`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec69537_1574_1_96`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec69537_1574_1_98`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_2805_1_193`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_2805_1_194`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_2805_1_197`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_2805_1_206`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_2805_1_208` and 133 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_GluingCorrection`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/GluingCorrection.lean), [`EffectiveVojta_Obstruction_FoldableTransport`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/FoldableTransport.lean), [`EffectiveVojta_Obstruction_HermiteCost`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/HermiteCost.lean), [`EffectiveVojta_Obstruction_IdentityCongruences`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/IdentityCongruences.lean), [`EffectiveVojta_Obstruction_PaddedPath`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/PaddedPath.lean), [`EffectiveVojta_Obstruction_Padding`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/Padding.lean), [`EffectiveVojta_Obstruction_SmallMasks`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/SmallMasks.lean), [`EffectiveVojta_Obstruction_TransportFamilies`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TransportFamilies.lean), [`EffectiveVojta_Obstruction_TransportParameters`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TransportParameters.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE401`, `OAIQ844VE403`, `OAIQ844VE404`, `OAIQ844VE405` and `OAIQ844VE406` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE414`, `OAIQ844VE416`, `OAIQ844VE417`, `OAIQ844VE418`, `OAIQ844VE419`, `OAIQ844VE420` and `OAIQ844VE421`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Pointwise.Set.ListOfFn
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Taylor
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
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.FieldTheory.Perfect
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
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.WittVector.Identities
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.GCongr
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_c9.hex_c1.Def_OAIQ844VE401
import Definitions.hex_ab.hex_ba.Def_OAIQ844VE403
import Definitions.hex_c4.hex_90.Def_OAIQ844VE404
import Definitions.hex_c9.hex_b9.Def_OAIQ844VE405
import Definitions.hex_2d.hex_a1.Def_OAIQ844VE406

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
theorem ec73929_6895_1_966 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)), @NonUnitalAlgHomClass.{0, 0, 0, 0} (@AlgHom.{0, 0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (ec73929_6895_1_59 p ec_h0) (ec73929_6895_1_155 B K H a p ec_h0) (ec73929_6895_1_151 B K H a p ec_h0) (ec73929_6895_1_181 B K H a p ec_h0) (ec73929_6895_1_178 B K H a p ec_h0)) (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@Semiring.toMonoid.{0} (ZMod p) (@CommSemiring.toSemiring.{0} (ZMod p) (ec73929_6895_1_59 p ec_h0))) (@NonAssocSemiring.toNonUnitalNonAssocSemiring.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@Semiring.toNonAssocSemiring.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (ec73929_6895_1_155 B K H a p ec_h0))) (@NonAssocSemiring.toNonUnitalNonAssocSemiring.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@Semiring.toNonAssocSemiring.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (ec73929_6895_1_151 B K H a p ec_h0))) (@Module.toDistribMulAction.{0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@CommSemiring.toSemiring.{0} (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@Semiring.toAddCommMonoid.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (ec73929_6895_1_155 B K H a p ec_h0)) (@Algebra.toModule.{0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (ec73929_6895_1_59 p ec_h0) (ec73929_6895_1_155 B K H a p ec_h0) (ec73929_6895_1_181 B K H a p ec_h0))) (@Module.toDistribMulAction.{0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@CommSemiring.toSemiring.{0} (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@Semiring.toAddCommMonoid.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (ec73929_6895_1_151 B K H a p ec_h0)) (@Algebra.toModule.{0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (ec73929_6895_1_59 p ec_h0) (ec73929_6895_1_151 B K H a p ec_h0) (ec73929_6895_1_178 B K H a p ec_h0))) (ec73929_6895_1_210 B K H a p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_894 B K H a p ec_h0

omit g [Fact p.Prime] in
theorem ec73929_6895_1_979 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) {a₁ a₂ : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)} (f : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → Prop), @Eq.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) a₁ a₂ → @Eq.{1} Prop (f a₁) (f a₂) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ @ec73929_6895_1_864 B K H a p ec_h0

omit g [Fact p.Prime] in
theorem ec73929_6895_1_986 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)), @AddMonoidHomClass.{0, 0, 0} (@AlgHom.{0, 0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p)) (ZMod p) (ec73929_6895_1_35 p) (ec73929_6895_1_143 B K H a p) (ec73929_6895_1_55 p) (ec73929_6895_1_166 B K H a p) (ec73929_6895_1_54 p)) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p)) (ZMod p) (@AddZeroClass.toAddZero.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p)) (@AddMonoid.toAddZeroClass.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p)) (@AddCommMonoid.toAddMonoid.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p)) (@NonUnitalNonAssocSemiring.toAddCommMonoid.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p)) (ec73929_6895_1_185 B K H a p))))) (@AddZeroClass.toAddZero.{0} (ZMod p) (@AddMonoid.toAddZeroClass.{0} (ZMod p) (ec73929_6895_1_11 p (@NonUnitalNonAssocSemiring.toAddCommMonoid.{0} (ZMod p) (ec73929_6895_1_88 p ec_h0))))) (ec73929_6895_1_196 B K H a p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_896 B K H a p ec_h0

omit g [Fact p.Prime] in
theorem ec73929_6895_1_1077 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)), @NonUnitalAlgHomClass.{0, 0, 0, 0} (@AlgHom.{0, 0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (ec73929_6895_1_59 p ec_h0) (ec73929_6895_1_155 B K H a p ec_h0) (ec73929_6895_1_151 B K H a p ec_h0) (ec73929_6895_1_181 B K H a p ec_h0) (ec73929_6895_1_178 B K H a p ec_h0)) (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@Semiring.toMonoid.{0} (ZMod p) (@CommSemiring.toSemiring.{0} (ZMod p) (ec73929_6895_1_59 p ec_h0))) (@NonAssocSemiring.toNonUnitalNonAssocSemiring.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@Semiring.toNonAssocSemiring.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (ec73929_6895_1_155 B K H a p ec_h0))) (@NonAssocSemiring.toNonUnitalNonAssocSemiring.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@Semiring.toNonAssocSemiring.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (ec73929_6895_1_151 B K H a p ec_h0))) (@Module.toDistribMulAction.{0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@CommSemiring.toSemiring.{0} (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@Semiring.toAddCommMonoid.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (ec73929_6895_1_155 B K H a p ec_h0)) (@Algebra.toModule.{0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (ec73929_6895_1_59 p ec_h0) (ec73929_6895_1_155 B K H a p ec_h0) (ec73929_6895_1_181 B K H a p ec_h0))) (@Module.toDistribMulAction.{0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@CommSemiring.toSemiring.{0} (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@Semiring.toAddCommMonoid.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (ec73929_6895_1_151 B K H a p ec_h0)) (@Algebra.toModule.{0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (ec73929_6895_1_59 p ec_h0) (ec73929_6895_1_151 B K H a p ec_h0) (ec73929_6895_1_178 B K H a p ec_h0))) (ec73929_6895_1_210 B K H a p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_966 B K H a p ec_h0

omit g [Fact p.Prime] in
theorem ec73929_6895_1_1079 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)), @AddMonoidHomClass.{0, 0, 0} (@AlgHom.{0, 0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p)) (ZMod p) (ec73929_6895_1_35 p) (ec73929_6895_1_143 B K H a p) (ec73929_6895_1_55 p) (ec73929_6895_1_166 B K H a p) (ec73929_6895_1_54 p)) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p)) (ZMod p) (@AddZeroClass.toAddZero.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p)) (@AddMonoid.toAddZeroClass.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p)) (@AddCommMonoid.toAddMonoid.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p)) (@NonUnitalNonAssocSemiring.toAddCommMonoid.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p)) (ec73929_6895_1_185 B K H a p))))) (@AddZeroClass.toAddZero.{0} (ZMod p) (@AddMonoid.toAddZeroClass.{0} (ZMod p) (ec73929_6895_1_11 p (@NonUnitalNonAssocSemiring.toAddCommMonoid.{0} (ZMod p) (ec73929_6895_1_88 p ec_h0))))) (ec73929_6895_1_196 B K H a p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_986 B K H a p ec_h0

omit g [Fact p.Prime] in
theorem ec73929_6895_1_1097 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) {a₁ a₂ : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)} (f : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → Prop), @Eq.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) a₁ a₂ → @Eq.{1} Prop (f a₁) (f a₂) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ @ec73929_6895_1_979 B K H a p ec_h0

omit g [Fact p.Prime] in
theorem ec73929_6895_1_1179 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)), @NonUnitalAlgHomClass.{0, 0, 0, 0} (@AlgHom.{0, 0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (ec73929_6895_1_59 p ec_h0) (ec73929_6895_1_155 B K H a p ec_h0) (ec73929_6895_1_151 B K H a p ec_h0) (ec73929_6895_1_181 B K H a p ec_h0) (ec73929_6895_1_178 B K H a p ec_h0)) (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@Semiring.toMonoid.{0} (ZMod p) (@CommSemiring.toSemiring.{0} (ZMod p) (ec73929_6895_1_59 p ec_h0))) (@NonAssocSemiring.toNonUnitalNonAssocSemiring.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@Semiring.toNonAssocSemiring.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (ec73929_6895_1_155 B K H a p ec_h0))) (@NonAssocSemiring.toNonUnitalNonAssocSemiring.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@Semiring.toNonAssocSemiring.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (ec73929_6895_1_151 B K H a p ec_h0))) (@Module.toDistribMulAction.{0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@CommSemiring.toSemiring.{0} (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@Semiring.toAddCommMonoid.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (ec73929_6895_1_155 B K H a p ec_h0)) (@Algebra.toModule.{0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (ec73929_6895_1_59 p ec_h0) (ec73929_6895_1_155 B K H a p ec_h0) (ec73929_6895_1_181 B K H a p ec_h0))) (@Module.toDistribMulAction.{0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@CommSemiring.toSemiring.{0} (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@Semiring.toAddCommMonoid.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (ec73929_6895_1_151 B K H a p ec_h0)) (@Algebra.toModule.{0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (ec73929_6895_1_59 p ec_h0) (ec73929_6895_1_151 B K H a p ec_h0) (ec73929_6895_1_178 B K H a p ec_h0))) (ec73929_6895_1_210 B K H a p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1077 B K H a p ec_h0

omit g [Fact p.Prime] in
theorem ec73929_6895_1_1189 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)), @AddMonoidHomClass.{0, 0, 0} (@AlgHom.{0, 0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p)) (ZMod p) (ec73929_6895_1_35 p) (ec73929_6895_1_143 B K H a p) (ec73929_6895_1_55 p) (ec73929_6895_1_166 B K H a p) (ec73929_6895_1_54 p)) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p)) (ZMod p) (@AddZeroClass.toAddZero.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p)) (@AddMonoid.toAddZeroClass.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p)) (@AddCommMonoid.toAddMonoid.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p)) (@NonUnitalNonAssocSemiring.toAddCommMonoid.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p)) (ec73929_6895_1_185 B K H a p))))) (@AddZeroClass.toAddZero.{0} (ZMod p) (@AddMonoid.toAddZeroClass.{0} (ZMod p) (ec73929_6895_1_11 p (@NonUnitalNonAssocSemiring.toAddCommMonoid.{0} (ZMod p) (ec73929_6895_1_88 p ec_h0))))) (ec73929_6895_1_196 B K H a p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1079 B K H a p ec_h0

omit g [Fact p.Prime] in
theorem ec73929_6895_1_1190 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) {a₁ a₂ : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)} (f : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → Prop), @Eq.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) a₁ a₂ → @Eq.{1} Prop (f a₁) (f a₂) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ @ec73929_6895_1_1097 B K H a p ec_h0

omit g [Fact p.Prime] in
theorem ec73929_6895_1_1285 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) {a₁ a₂ : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)} (f : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → Prop), @Eq.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) a₁ a₂ → @Eq.{1} Prop (f a₁) (f a₂) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ @ec73929_6895_1_1190 B K H a p ec_h0

omit g [Fact p.Prime] in
theorem ec73929_6895_1_1288 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)), @AddMonoidHomClass.{0, 0, 0} (@AlgHom.{0, 0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p)) (ZMod p) (ec73929_6895_1_35 p) (ec73929_6895_1_143 B K H a p) (ec73929_6895_1_55 p) (ec73929_6895_1_166 B K H a p) (ec73929_6895_1_54 p)) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p)) (ZMod p) (@AddZeroClass.toAddZero.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p)) (@AddMonoid.toAddZeroClass.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p)) (@AddCommMonoid.toAddMonoid.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p)) (@NonUnitalNonAssocSemiring.toAddCommMonoid.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p)) (ec73929_6895_1_185 B K H a p))))) (@AddZeroClass.toAddZero.{0} (ZMod p) (@AddMonoid.toAddZeroClass.{0} (ZMod p) (ec73929_6895_1_11 p (@NonUnitalNonAssocSemiring.toAddCommMonoid.{0} (ZMod p) (ec73929_6895_1_88 p ec_h0))))) (ec73929_6895_1_196 B K H a p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1189 B K H a p ec_h0

omit g [Fact p.Prime] in
theorem ec73929_6895_1_1302 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)), @NonUnitalAlgHomClass.{0, 0, 0, 0} (@AlgHom.{0, 0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (ec73929_6895_1_59 p ec_h0) (ec73929_6895_1_155 B K H a p ec_h0) (ec73929_6895_1_151 B K H a p ec_h0) (ec73929_6895_1_181 B K H a p ec_h0) (ec73929_6895_1_178 B K H a p ec_h0)) (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@Semiring.toMonoid.{0} (ZMod p) (@CommSemiring.toSemiring.{0} (ZMod p) (ec73929_6895_1_59 p ec_h0))) (@NonAssocSemiring.toNonUnitalNonAssocSemiring.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@Semiring.toNonAssocSemiring.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (ec73929_6895_1_155 B K H a p ec_h0))) (@NonAssocSemiring.toNonUnitalNonAssocSemiring.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@Semiring.toNonAssocSemiring.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (ec73929_6895_1_151 B K H a p ec_h0))) (@Module.toDistribMulAction.{0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@CommSemiring.toSemiring.{0} (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@Semiring.toAddCommMonoid.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (ec73929_6895_1_155 B K H a p ec_h0)) (@Algebra.toModule.{0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (ec73929_6895_1_59 p ec_h0) (ec73929_6895_1_155 B K H a p ec_h0) (ec73929_6895_1_181 B K H a p ec_h0))) (@Module.toDistribMulAction.{0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@CommSemiring.toSemiring.{0} (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@Semiring.toAddCommMonoid.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (ec73929_6895_1_151 B K H a p ec_h0)) (@Algebra.toModule.{0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (ec73929_6895_1_59 p ec_h0) (ec73929_6895_1_151 B K H a p ec_h0) (ec73929_6895_1_178 B K H a p ec_h0))) (ec73929_6895_1_210 B K H a p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1179 B K H a p ec_h0

end Augmented

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_TransportParameters
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instLattice _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderZ _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Quantitative bounds for simultaneous transport

A cost `d` bounds the leakage and, after multiplication by the rate
at the given label, the logarithm of each absolute row sum. These
bounds add under composition.

The hierarchy bounds `S^300` by `X`, `exp (10000 * X)` by `H`, and
`H²` by `log q`. We use `span P a` for `exp (-a * X) * H`. In particular
`span P 388` bounds the log size of the helper values.
-/

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport

open OAI.NumberTheory.ABC Decoder Transport Real

variable (P : ProbeParameters)

namespace Setup

variable {P} (C : Setup P)

theorem ec74239_3176_1_998 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 388212548) ec74239_3176_1_327 (ec74239_3176_1_884 P) ec74239_3176_1_314 (ec74239_3176_1_856 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_3176_1_905 P ec74239_3176_1_314 ec74239_3176_1_43 (ec74239_3176_1_856 P) (ec74239_3176_1_901 P)

theorem ec74239_3176_1_1014 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 388212548) ec74239_3176_1_327 (ec74239_3176_1_884 P) ec74239_3176_1_297 (ec74239_3176_1_846 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_3176_1_905 P ec74239_3176_1_297 ec74239_3176_1_36 (ec74239_3176_1_846 P) (ec74239_3176_1_998 P)

theorem ec74239_3176_1_1016 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec74239_3176_1_347) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_3176_1_50 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec74239_3176_1_347 (ec74239_3176_1_50 P) (ec74239_3176_1_367 P) ec74239_3176_1_1013

theorem ec74239_3176_1_1021 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Inv.inv.{0} Real Real.instInv (ec74239_3176_1_307 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec74239_3176_1_325 P).2.1 ((ec74239_3176_1_258 P).1 (ec74239_3176_1_1018 P))

theorem ec74239_3176_1_1024 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec74239_3176_1_304 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec74239_3176_1_80 P) (ec74239_3176_1_304 P) ((ec74239_3176_1_69 P).2.1 (ec74239_3176_1_1018 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec74239_3176_1_304 P) (ec74239_3176_1_80 P) (ec74239_3176_1_507 P))

theorem ec74239_3176_1_1032 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 388212548) ec74239_3176_1_327 (ec74239_3176_1_884 P) ec74239_3176_1_291 (ec74239_3176_1_827 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_3176_1_905 P ec74239_3176_1_291 ec74239_3176_1_44 (ec74239_3176_1_827 P) (ec74239_3176_1_1014 P)

theorem ec74239_3176_1_1040 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 388212548) ec74239_3176_1_327 (ec74239_3176_1_884 P) ec74239_3176_1_271 (ec74239_3176_1_806 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_3176_1_905 P ec74239_3176_1_271 ec74239_3176_1_39 (ec74239_3176_1_806 P) (ec74239_3176_1_1032 P)

theorem ec74239_3176_1_1058 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 388212548) ec74239_3176_1_327 (ec74239_3176_1_884 P) ec74239_3176_1_252 (ec74239_3176_1_790 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_3176_1_905 P ec74239_3176_1_252 (ec74239_3176_1_37 P) (ec74239_3176_1_790 P) (ec74239_3176_1_1040 P)

theorem ec74239_3176_1_1061 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 388212548) ec74239_3176_1_327 (ec74239_3176_1_884 P)) (ec74239_3176_1_61 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_3176_1_327 ec74239_3176_1_196) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_3176_1_904 P ec74239_3176_1_196 (ec74239_3176_1_61 P) (ec74239_3176_1_763 P) (ec74239_3176_1_1058 P)

theorem ec74239_3176_1_1062 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 388212548) ec74239_3176_1_327 (ec74239_3176_1_884 P) ec74239_3176_1_196 (ec74239_3176_1_763 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_3176_1_905 P ec74239_3176_1_196 (ec74239_3176_1_61 P) (ec74239_3176_1_763 P) (ec74239_3176_1_1058 P)

theorem ec74239_3176_1_1063 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 388212548) ec74239_3176_1_327 (ec74239_3176_1_884 P) ec74239_3176_1_156 (ec74239_3176_1_729 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_3176_1_905 P ec74239_3176_1_156 (ec74239_3176_1_97 P) (ec74239_3176_1_729 P) (ec74239_3176_1_1062 P)

theorem ec74239_3176_1_1066 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 388212548) ec74239_3176_1_327 (ec74239_3176_1_884 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec74239_3176_1_317) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec74239_3176_1_327 ec74239_3176_1_116) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_3176_1_902 P ec74239_3176_1_116 ec74239_3176_1_317 (ec74239_3176_1_644 P) (ec74239_3176_1_1063 P)

theorem ec74239_3176_1_1067 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 388212548) ec74239_3176_1_327 (ec74239_3176_1_884 P) ec74239_3176_1_116 (ec74239_3176_1_644 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_3176_1_905 P ec74239_3176_1_116 ec74239_3176_1_317 (ec74239_3176_1_644 P) (ec74239_3176_1_1063 P)

theorem ec74239_3176_1_1068 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 388212548) ec74239_3176_1_327 (ec74239_3176_1_884 P) ec74239_3176_1_68 ec74239_3176_1_481 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_3176_1_905 P ec74239_3176_1_68 (ec74239_3176_1_322 P) ec74239_3176_1_481 (ec74239_3176_1_1067 P)

theorem ec74239_3176_1_1069 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 388212548) ec74239_3176_1_327 (ec74239_3176_1_884 P) ec74239_3176_1_3 ec74239_3176_1_204 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_3176_1_905 P ec74239_3176_1_3 ec74239_3176_1_366 ec74239_3176_1_204 (ec74239_3176_1_1068 P)

theorem ec74239_3176_1_1081 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_903 P) (Nat.mul (Nat.succ (nat_lit 381672)) ec74239_3176_1_603) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_3176_1_910 P ec74239_3176_1_603 Bool.true (nat_lit 381672) (ec74239_3176_1_906 P ec74239_3176_1_129 ec74239_3176_1_331 ec74239_3176_1_360 ec74239_3176_1_411 (ec74239_3176_1_912 P ec74239_3176_1_83 ec74239_3176_1_345 (nat_lit 69) (ec74239_3176_1_902 P (nat_lit 1) ec74239_3176_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 388212548)) (ec74239_3176_1_1069 P))) (ec74239_3176_1_908 P ec74239_3176_1_317 ec74239_3176_1_388 (nat_lit 100) (ec74239_3176_1_904 P ec74239_3176_1_116 ec74239_3176_1_317 (ec74239_3176_1_644 P) (ec74239_3176_1_1063 P))) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1)

theorem ec74239_3176_1_1083 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_903 P) (Nat.mul (Nat.succ (nat_lit 1913599)) ec74239_3176_1_600) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_3176_1_910 P ec74239_3176_1_600 Bool.false (nat_lit 1913599) (ec74239_3176_1_913 P ec74239_3176_1_366 (ec74239_3176_1_97 P) ec74239_3176_1_357 ec74239_3176_1_407 (ec74239_3176_1_902 P ec74239_3176_1_3 ec74239_3176_1_366 ec74239_3176_1_204 (ec74239_3176_1_1068 P)) (ec74239_3176_1_904 P ec74239_3176_1_156 (ec74239_3176_1_97 P) (ec74239_3176_1_729 P) (ec74239_3176_1_1062 P)) (ec74239_3176_1_1016 P))

theorem ec74239_3176_1_1089 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec74239_3176_1_37 P) ec74239_3176_1_335) (ec74239_3176_1_61 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_903 P) (Nat.add ec74239_3176_1_642 ec74239_3176_1_430) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_3176_1_913 P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec74239_3176_1_37 P) ec74239_3176_1_335) (ec74239_3176_1_61 P) ec74239_3176_1_642 ec74239_3176_1_430 (ec74239_3176_1_911 P (ec74239_3176_1_37 P) ec74239_3176_1_335 ec74239_3176_1_449 ec74239_3176_1_406 (ec74239_3176_1_902 P ec74239_3176_1_252 (ec74239_3176_1_37 P) (ec74239_3176_1_790 P) (ec74239_3176_1_1040 P)) (ec74239_3176_1_933 P (nat_lit 7) (ec74239_3176_1_1066 P))) (ec74239_3176_1_1061 P)

theorem ec74239_3176_1_1111 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_3176_1_1043 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec74239_3176_1_36) ec74239_3176_1_695 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_3176_1_1043 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec74239_3176_1_70 ec74239_3176_1_36)) (Nat.add ec74239_3176_1_801 ec74239_3176_1_695) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1053 P C ec74239_3176_1_70 ec74239_3176_1_36 ec74239_3176_1_801 ec74239_3176_1_695 (ec74239_3176_1_1052 P C ec74239_3176_1_44 ec74239_3176_1_798 (nat_lit 6) (ec74239_3176_1_1042 P C ec74239_3176_1_643 ec74239_3176_1_44 (ec74239_3176_1_1039 P C) (ec74239_3176_1_1045 P C)))

theorem ec74239_3176_1_1122 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_903 P) (Nat.add ec74239_3176_1_701 ec74239_3176_1_618) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_3176_1_907 P ec74239_3176_1_701 ec74239_3176_1_618 Bool.false Bool.false (ec74239_3176_1_910 P ec74239_3176_1_697 Bool.false (nat_lit 1913599) (ec74239_3176_1_909 P ec74239_3176_1_77 ec74239_3176_1_36 ec74239_3176_1_513 ec74239_3176_1_483 (ec74239_3176_1_912 P ec74239_3176_1_43 ec74239_3176_1_496 (nat_lit 6) (ec74239_3176_1_902 P ec74239_3176_1_314 ec74239_3176_1_43 (ec74239_3176_1_856 P) (ec74239_3176_1_901 P))) (ec74239_3176_1_904 P ec74239_3176_1_297 ec74239_3176_1_36 (ec74239_3176_1_846 P) (ec74239_3176_1_998 P)) ec74239_3176_1_137)) (ec74239_3176_1_1083 P)

theorem ec74239_3176_1_1134 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_903 P) (Nat.add ec74239_3176_1_641 ec74239_3176_1_778) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_3176_1_907 P ec74239_3176_1_641 ec74239_3176_1_778 Bool.false Bool.false (ec74239_3176_1_910 P ec74239_3176_1_629 Bool.false (nat_lit 1913599) (ec74239_3176_1_909 P ec74239_3176_1_39 ec74239_3176_1_366 ec74239_3176_1_454 ec74239_3176_1_358 (ec74239_3176_1_902 P ec74239_3176_1_271 ec74239_3176_1_39 (ec74239_3176_1_806 P) (ec74239_3176_1_1032 P)) (ec74239_3176_1_904 P ec74239_3176_1_3 ec74239_3176_1_366 ec74239_3176_1_204 (ec74239_3176_1_1068 P)) ec74239_3176_1_540)) (ec74239_3176_1_910 P ec74239_3176_1_775 Bool.false (nat_lit 1913599) (ec74239_3176_1_909 P ec74239_3176_1_199 ec74239_3176_1_39 ec74239_3176_1_683 ec74239_3176_1_456 (ec74239_3176_1_911 P ec74239_3176_1_70 ec74239_3176_1_36 ec74239_3176_1_476 ec74239_3176_1_480 (ec74239_3176_1_912 P ec74239_3176_1_44 ec74239_3176_1_469 (nat_lit 6) (ec74239_3176_1_902 P ec74239_3176_1_291 ec74239_3176_1_44 (ec74239_3176_1_827 P) (ec74239_3176_1_1014 P))) (ec74239_3176_1_902 P ec74239_3176_1_297 ec74239_3176_1_36 (ec74239_3176_1_846 P) (ec74239_3176_1_998 P))) (ec74239_3176_1_904 P ec74239_3176_1_271 ec74239_3176_1_39 (ec74239_3176_1_806 P) (ec74239_3176_1_1032 P)) ec74239_3176_1_227))

theorem ec74239_3176_1_1142 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_903 P) (Nat.add ec74239_3176_1_382 ec74239_3176_1_619) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_3176_1_907 P ec74239_3176_1_382 ec74239_3176_1_619 Bool.true Bool.true (ec74239_3176_1_910 P ec74239_3176_1_362 Bool.true (nat_lit 26335436) (ec74239_3176_1_906 P OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec74239_3176_1_83 (nat_lit 0) ec74239_3176_1_353 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec74239_3176_1_903 P)) (ec74239_3176_1_904 P (nat_lit 1) ec74239_3176_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 388212548)) (ec74239_3176_1_1069 P)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec74239_3176_1_1081 P)

theorem ec74239_3176_1_1145 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_625 P) (Nat.add ec74239_3176_1_352 ec74239_3176_1_369) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_3176_1_1133 P (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec74239_3176_1_625 P) ec74239_3176_1_350 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec74239_3176_1_625 P) ec74239_3176_1_366 (ec74239_3176_1_97 P) ec74239_3176_1_203 ec74239_3176_1_257 (ec74239_3176_1_623 P ec74239_3176_1_0 ec74239_3176_1_366 ec74239_3176_1_216 (ec74239_3176_1_838 P)) (ec74239_3176_1_626 P ec74239_3176_1_53 (ec74239_3176_1_97 P) ec74239_3176_1_477 (ec74239_3176_1_627 P)) (ec74239_3176_1_1016 P)))

theorem ec74239_3176_1_1146 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec74239_3176_1_128 (ec74239_3176_1_174 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_3176_1_155 (ec74239_3176_1_583 P) (Nat.add ec74239_3176_1_352 ec74239_3176_1_369) ec74239_3176_1_128 (ec74239_3176_1_174 P) ec74239_3176_1_211 (Nat.mul (nat_lit 256) ec74239_3176_1_243) (ec74239_3176_1_634 P ec74239_3176_1_83 ec74239_3176_1_153 (nat_lit 3519) (ec74239_3176_1_626 P (nat_lit 1) ec74239_3176_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) (ec74239_3176_1_917 P))) (ec74239_3176_1_631 P (ec74239_3176_1_97 P) ec74239_3176_1_243 (nat_lit 256) (ec74239_3176_1_623 P ec74239_3176_1_53 (ec74239_3176_1_97 P) ec74239_3176_1_477 (ec74239_3176_1_627 P))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec74239_3176_1_1145 P)

theorem ec74239_3176_1_1149 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_494 P) (Nat.add ec74239_3176_1_190 ec74239_3176_1_269) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec74239_3176_1_494 P) ec74239_3176_1_128 (ec74239_3176_1_174 P) ec74239_3176_1_190 ec74239_3176_1_269 (ec74239_3176_1_500 P ec74239_3176_1_83 ec74239_3176_1_150 (nat_lit 3519) (ec74239_3176_1_489 P (nat_lit 1) ec74239_3176_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) (ec74239_3176_1_836 P))) (ec74239_3176_1_502 P (ec74239_3176_1_97 P) ec74239_3176_1_257 (nat_lit 256) (ec74239_3176_1_491 P ec74239_3176_1_53 (ec74239_3176_1_97 P) (ec74239_3176_1_315 P) (ec74239_3176_1_487 P))) (ec74239_3176_1_1146 P)

theorem ec74239_3176_1_1150 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_494 P) ec74239_3176_1_368 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_494 P) (Nat.add ec74239_3176_1_355 ec74239_3176_1_368) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec74239_3176_1_494 P) ec74239_3176_1_355 ec74239_3176_1_368 Bool.true Bool.false (ec74239_3176_1_1149 P)

theorem ec74239_3176_1_1156 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_494 P) (Nat.add ec74239_3176_1_355 ec74239_3176_1_368) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_3176_1_1150 P (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec74239_3176_1_494 P) ec74239_3176_1_351 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec74239_3176_1_494 P) (ec74239_3176_1_97 P) (ec74239_3176_1_61 P) ec74239_3176_1_243 ec74239_3176_1_220 (ec74239_3176_1_489 P ec74239_3176_1_53 (ec74239_3176_1_97 P) (ec74239_3176_1_315 P) (ec74239_3176_1_487 P)) (ec74239_3176_1_491 P ec74239_3176_1_0 (ec74239_3176_1_61 P) ec74239_3176_1_216 (ec74239_3176_1_766 P)) (ec74239_3176_1_1019 P)))

theorem ec74239_3176_1_1160 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_903 P) (Nat.add ec74239_3176_1_655 ec74239_3176_1_808) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_3176_1_907 P ec74239_3176_1_655 ec74239_3176_1_808 Bool.false Bool.false (ec74239_3176_1_910 P ec74239_3176_1_646 Bool.false (nat_lit 11481599) (ec74239_3176_1_909 P ec74239_3176_1_317 ec74239_3176_1_44 ec74239_3176_1_394 ec74239_3176_1_472 (ec74239_3176_1_1066 P) (ec74239_3176_1_904 P ec74239_3176_1_291 ec74239_3176_1_44 (ec74239_3176_1_827 P) (ec74239_3176_1_1014 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false))) (ec74239_3176_1_1122 P)

theorem ec74239_3176_1_1164 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec74239_3176_1_128 (ec74239_3176_1_103 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_3176_1_155 (ec74239_3176_1_425 P) ec74239_3176_1_562 ec74239_3176_1_128 (ec74239_3176_1_103 P) ec74239_3176_1_211 ec74239_3176_1_249 (ec74239_3176_1_502 P ec74239_3176_1_83 ec74239_3176_1_153 (nat_lit 3519) (ec74239_3176_1_491 P (nat_lit 1) ec74239_3176_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) (ec74239_3176_1_836 P))) (ec74239_3176_1_500 P (ec74239_3176_1_61 P) ec74239_3176_1_203 (nat_lit 256) (ec74239_3176_1_489 P ec74239_3176_1_0 (ec74239_3176_1_61 P) ec74239_3176_1_216 (ec74239_3176_1_766 P))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec74239_3176_1_1156 P)

theorem ec74239_3176_1_1165 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_903 P) ec74239_3176_1_885 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_903 P) (Nat.add ec74239_3176_1_868 ec74239_3176_1_885) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_3176_1_907 P ec74239_3176_1_868 ec74239_3176_1_885 Bool.false Bool.false (ec74239_3176_1_1160 P)

theorem ec74239_3176_1_1166 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_596 P) (Nat.add ec74239_3176_1_217 ec74239_3176_1_278) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec74239_3176_1_596 P) ec74239_3176_1_128 (ec74239_3176_1_103 P) ec74239_3176_1_217 ec74239_3176_1_278 (ec74239_3176_1_597 P ec74239_3176_1_83 ec74239_3176_1_168 (nat_lit 3519) (ec74239_3176_1_591 P (nat_lit 1) ec74239_3176_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4531024)) (ec74239_3176_1_890 P))) (ec74239_3176_1_598 P (ec74239_3176_1_61 P) ec74239_3176_1_235 (nat_lit 256) (ec74239_3176_1_589 P ec74239_3176_1_65 (ec74239_3176_1_61 P) (ec74239_3176_1_453 P) (ec74239_3176_1_594 P))) (ec74239_3176_1_1164 P)

theorem ec74239_3176_1_1167 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_596 P) (Nat.mul (Nat.succ (nat_lit 299)) ec74239_3176_1_364) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_3176_1_599 P ec74239_3176_1_364 Bool.true (nat_lit 299) (ec74239_3176_1_1166 P)

theorem ec74239_3176_1_1168 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_596 P) ec74239_3176_1_384 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_596 P) (Nat.add ec74239_3176_1_381 ec74239_3176_1_384) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec74239_3176_1_596 P) ec74239_3176_1_381 ec74239_3176_1_384 Bool.true Bool.false (ec74239_3176_1_1167 P)

theorem ec74239_3176_1_1169 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_903 P) (Nat.add ec74239_3176_1_678 ec74239_3176_1_715) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_3176_1_907 P ec74239_3176_1_678 ec74239_3176_1_715 Bool.false Bool.true (ec74239_3176_1_910 P ec74239_3176_1_666 Bool.false (nat_lit 44849) (ec74239_3176_1_913 P ec74239_3176_1_329 ec74239_3176_1_78 ec74239_3176_1_412 ec74239_3176_1_509 (ec74239_3176_1_933 P (nat_lit 594) (ec74239_3176_1_1066 P)) (ec74239_3176_1_908 P ec74239_3176_1_43 ec74239_3176_1_497 (nat_lit 256) (ec74239_3176_1_904 P ec74239_3176_1_314 ec74239_3176_1_43 (ec74239_3176_1_856 P) (ec74239_3176_1_901 P))) ec74239_3176_1_228)) (ec74239_3176_1_1142 P)

theorem ec74239_3176_1_1170 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_596 P) (Nat.add ec74239_3176_1_381 ec74239_3176_1_384) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_3176_1_1168 P (ec74239_3176_1_599 P ec74239_3176_1_361 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec74239_3176_1_596 P) (ec74239_3176_1_109 P) (ec74239_3176_1_322 P) ec74239_3176_1_275 ec74239_3176_1_207 (ec74239_3176_1_597 P (ec74239_3176_1_61 P) ec74239_3176_1_247 (nat_lit 300) (ec74239_3176_1_591 P ec74239_3176_1_65 (ec74239_3176_1_61 P) (ec74239_3176_1_453 P) (ec74239_3176_1_594 P))) (ec74239_3176_1_589 P ec74239_3176_1_33 (ec74239_3176_1_322 P) ec74239_3176_1_210 (ec74239_3176_1_816 P)) (ec74239_3176_1_262 P)))

theorem ec74239_3176_1_1179 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_903 P) ec74239_3176_1_898 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_903 P) (Nat.add ec74239_3176_1_830 ec74239_3176_1_898) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_3176_1_907 P ec74239_3176_1_830 ec74239_3176_1_898 Bool.true Bool.false (ec74239_3176_1_1169 P)

theorem ec74239_3176_1_1180 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec74239_3176_1_138 (ec74239_3176_1_340 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4531024) ec74239_3176_1_91 (ec74239_3176_1_527 P) (Nat.add ec74239_3176_1_381 ec74239_3176_1_384) ec74239_3176_1_138 (ec74239_3176_1_340 P) (Nat.mul (nat_lit 263925) ec74239_3176_1_175) (Nat.mul (nat_lit 64) ec74239_3176_1_223) (ec74239_3176_1_598 P ec74239_3176_1_83 ec74239_3176_1_175 (nat_lit 263925) (ec74239_3176_1_589 P (nat_lit 1) ec74239_3176_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4531024)) (ec74239_3176_1_890 P))) (ec74239_3176_1_597 P (ec74239_3176_1_322 P) ec74239_3176_1_223 (nat_lit 64) (ec74239_3176_1_591 P ec74239_3176_1_33 (ec74239_3176_1_322 P) ec74239_3176_1_210 (ec74239_3176_1_816 P))) (nat_lit 3) (@Eq.refl.{1} Bool Bool.true) (ec74239_3176_1_1170 P)

theorem ec74239_3176_1_1181 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_903 P) (Nat.add ec74239_3176_1_638 ec74239_3176_1_845) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_3176_1_907 P ec74239_3176_1_638 ec74239_3176_1_845 Bool.false Bool.false (ec74239_3176_1_910 P ec74239_3176_1_630 Bool.false (nat_lit 6399) (ec74239_3176_1_909 P (ec74239_3176_1_109 P) (ec74239_3176_1_322 P) ec74239_3176_1_438 ec74239_3176_1_376 (ec74239_3176_1_912 P (ec74239_3176_1_61 P) ec74239_3176_1_432 (nat_lit 300) (ec74239_3176_1_902 P ec74239_3176_1_196 (ec74239_3176_1_61 P) (ec74239_3176_1_763 P) (ec74239_3176_1_1058 P))) (ec74239_3176_1_904 P ec74239_3176_1_68 (ec74239_3176_1_322 P) ec74239_3176_1_481 (ec74239_3176_1_1067 P)) (ec74239_3176_1_262 P))) (ec74239_3176_1_1134 P)

theorem ec74239_3176_1_1187 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_705 P) (Nat.add ec74239_3176_1_256 ec74239_3176_1_289) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_3176_1_711 P ec74239_3176_1_138 (ec74239_3176_1_340 P) ec74239_3176_1_256 ec74239_3176_1_289 (ec74239_3176_1_706 P ec74239_3176_1_83 ec74239_3176_1_185 (nat_lit 263925) (ec74239_3176_1_703 P (nat_lit 1) ec74239_3176_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 10725960)) (ec74239_3176_1_968 P))) (ec74239_3176_1_712 P (ec74239_3176_1_322 P) ec74239_3176_1_266 (nat_lit 64) (ec74239_3176_1_702 P ec74239_3176_1_64 (ec74239_3176_1_322 P) ec74239_3176_1_337 (ec74239_3176_1_895 P))) (ec74239_3176_1_1180 P)

theorem ec74239_3176_1_1188 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_705 P) (Nat.mul (Nat.succ (nat_lit 9)) ec74239_3176_1_396) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_3176_1_710 P ec74239_3176_1_396 Bool.true (nat_lit 9) (ec74239_3176_1_1187 P)

theorem ec74239_3176_1_1189 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_705 P) ec74239_3176_1_279 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_705 P) (Nat.add ec74239_3176_1_418 ec74239_3176_1_279) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_3176_1_708 P ec74239_3176_1_418 ec74239_3176_1_279 Bool.true Bool.true (ec74239_3176_1_1188 P)

theorem ec74239_3176_1_1192 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_705 P) (Nat.add ec74239_3176_1_418 ec74239_3176_1_279) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_3176_1_1189 P (ec74239_3176_1_710 P ec74239_3176_1_240 Bool.true (nat_lit 2610577) (ec74239_3176_1_711 P OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec74239_3176_1_83 (nat_lit 0) ec74239_3176_1_213 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec74239_3176_1_705 P)) (ec74239_3176_1_989 P) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

theorem ec74239_3176_1_1196 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 63759253825652) ec74239_3176_1_647 (ec74239_3176_1_1041 P C)) ec74239_3176_1_45 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_3176_1_647 ec74239_3176_1_601) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1046 P C ec74239_3176_1_601 ec74239_3176_1_45 (ec74239_3176_1_1031 P C) (ec74239_3176_1_1185 P C)

theorem ec74239_3176_1_1198 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_705 P) (Nat.add ec74239_3176_1_549 ec74239_3176_1_529) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_3176_1_708 P ec74239_3176_1_549 ec74239_3176_1_529 Bool.true Bool.true (ec74239_3176_1_708 P ec74239_3176_1_293 ec74239_3176_1_437 Bool.false Bool.true (ec74239_3176_1_710 P ec74239_3176_1_276 Bool.false (nat_lit 639) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec74239_3176_1_705 P) ec74239_3176_1_131 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec74239_3176_1_230 (nat_lit 0) (ec74239_3176_1_703 P ec74239_3176_1_13 ec74239_3176_1_131 ec74239_3176_1_187 (ec74239_3176_1_953 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec74239_3176_1_705 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec74239_3176_1_131 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false)))) (ec74239_3176_1_710 P ec74239_3176_1_410 Bool.true (nat_lit 4095) (ec74239_3176_1_711 P ec74239_3176_1_326 ec74239_3176_1_119 ec74239_3176_1_296 ec74239_3176_1_245 (ec74239_3176_1_706 P ec74239_3176_1_317 ec74239_3176_1_286 (nat_lit 10) (ec74239_3176_1_703 P ec74239_3176_1_95 ec74239_3176_1_317 (ec74239_3176_1_536 P) (ec74239_3176_1_704 P))) (ec74239_3176_1_712 P ec74239_3176_1_83 ec74239_3176_1_213 (nat_lit 7) (ec74239_3176_1_989 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 680) ec74239_3176_1_58 ec74239_3176_1_445 (Nat.add ec74239_3176_1_192 ec74239_3176_1_151) ec74239_3176_1_326 ec74239_3176_1_119 (Nat.mul (nat_lit 10) ec74239_3176_1_171) (Nat.mul (nat_lit 7) ec74239_3176_1_108) (ec74239_3176_1_498 ec74239_3176_1_317 ec74239_3176_1_171 (nat_lit 10) (ec74239_3176_1_493 ec74239_3176_1_25 ec74239_3176_1_317 ec74239_3176_1_201 ec74239_3176_1_490)) (ec74239_3176_1_501 ec74239_3176_1_83 ec74239_3176_1_108 (nat_lit 7) (ec74239_3176_1_495 (nat_lit 1) ec74239_3176_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec74239_3176_1_767)) (nat_lit 9) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec74239_3176_1_492 ec74239_3176_1_331 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec74239_3176_1_83) ec74239_3176_1_192 ec74239_3176_1_151 (ec74239_3176_1_501 ec74239_3176_1_317 ec74239_3176_1_144 (nat_lit 100) (ec74239_3176_1_495 ec74239_3176_1_25 ec74239_3176_1_317 ec74239_3176_1_201 ec74239_3176_1_490)) (ec74239_3176_1_498 ec74239_3176_1_83 ec74239_3176_1_105 (nat_lit 70) (ec74239_3176_1_493 (nat_lit 1) ec74239_3176_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec74239_3176_1_767)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2))))) (ec74239_3176_1_1192 P)

theorem ec74239_3176_1_1200 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec74239_3176_1_401 (ec74239_3176_1_322 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 10725960) ec74239_3176_1_166 (ec74239_3176_1_676 P) (Nat.add ec74239_3176_1_549 ec74239_3176_1_529) ec74239_3176_1_401 (ec74239_3176_1_322 P) (Nat.add ec74239_3176_1_255 ec74239_3176_1_305) (ec74239_3176_1_177 ec74239_3176_1_64) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec74239_3176_1_705 P) ec74239_3176_1_131 ec74239_3176_1_330 ec74239_3176_1_255 ec74239_3176_1_305 (ec74239_3176_1_702 P ec74239_3176_1_13 ec74239_3176_1_131 ec74239_3176_1_187 (ec74239_3176_1_953 P)) (ec74239_3176_1_712 P ec74239_3176_1_317 ec74239_3176_1_287 (nat_lit 64) (ec74239_3176_1_702 P ec74239_3176_1_95 ec74239_3176_1_317 (ec74239_3176_1_536 P) (ec74239_3176_1_704 P)))) (ec74239_3176_1_703 P ec74239_3176_1_64 (ec74239_3176_1_322 P) ec74239_3176_1_337 (ec74239_3176_1_895 P)) (nat_lit 639) (@Eq.refl.{1} Bool Bool.true) (ec74239_3176_1_1198 P)

theorem ec74239_3176_1_1205 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec74239_3176_1_309 P) ec74239_3176_1_122 → False :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec74239_3176_1_309 P) ec74239_3176_1_122) (ec74239_3176_1_322 P) ec74239_3176_1_401 (ec74239_3176_1_41 (nat_lit 0) (nat_lit 64) (ec74239_3176_1_309 P) ec74239_3176_1_83 (ec74239_3176_1_1020 P)) (ec74239_3176_1_1200 P)

theorem ec74239_3176_1_1206 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec74239_3176_1_122 (ec74239_3176_1_309 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec74239_3176_1_309 P) ec74239_3176_1_122 (ec74239_3176_1_1205 P)

theorem ec74239_3176_1_1223 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_903 P) (Nat.add ec74239_3176_1_830 ec74239_3176_1_898) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_3176_1_1179 P (ec74239_3176_1_1181 P)

theorem ec74239_3176_1_1224 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_903 P) ec74239_3176_1_962 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_903 P) (Nat.add ec74239_3176_1_959 ec74239_3176_1_962) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_3176_1_907 P ec74239_3176_1_959 ec74239_3176_1_962 Bool.true Bool.false (ec74239_3176_1_1223 P)

theorem ec74239_3176_1_1233 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 63759253825652) ec74239_3176_1_647 (ec74239_3176_1_1041 P C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec74239_3176_1_416 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec74239_3176_1_647 ec74239_3176_1_511) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1042 P C ec74239_3176_1_511 (ec74239_3176_1_416 P) (ec74239_3176_1_1011 P C) (ec74239_3176_1_1228 P C)

theorem ec74239_3176_1_1237 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_975 P C) (Nat.add ec74239_3176_1_428 ec74239_3176_1_468) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1183 P C (ec74239_3176_1_1206 P)

theorem ec74239_3176_1_1238 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_975 P C) (Nat.mul (Nat.succ (nat_lit 91)) ec74239_3176_1_656) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_982 P C ec74239_3176_1_656 Bool.true (nat_lit 91) (ec74239_3176_1_1237 P C)

theorem ec74239_3176_1_1241 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_3176_1_1043 P C) (ec74239_3176_1_161 P ec74239_3176_1_45) ec74239_3176_1_881 → @Eq.{1} Real (ec74239_3176_1_416 P) (ec74239_3176_1_161 P ec74239_3176_1_45) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.add ec74239_3176_1_764 ec74239_3176_1_881) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1050 P C (ec74239_3176_1_416 P) (ec74239_3176_1_161 P ec74239_3176_1_45) ec74239_3176_1_764 ec74239_3176_1_881 (ec74239_3176_1_1233 P C)

theorem ec74239_3176_1_1258 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 63759253825652) ec74239_3176_1_647 (ec74239_3176_1_1041 P C)) (ec74239_3176_1_121 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_3176_1_647 ec74239_3176_1_473) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1046 P C ec74239_3176_1_473 (ec74239_3176_1_121 P) (ec74239_3176_1_1005 P C) (ec74239_3176_1_1251 P C)

theorem ec74239_3176_1_1259 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_3176_1_1043 P C) ec74239_3176_1_45 ec74239_3176_1_786 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_3176_1_1043 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec74239_3176_1_121 P) ec74239_3176_1_45) (Nat.add ec74239_3176_1_753 ec74239_3176_1_786) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1048 P C (ec74239_3176_1_121 P) ec74239_3176_1_45 ec74239_3176_1_753 ec74239_3176_1_786 (ec74239_3176_1_1258 P C)

theorem ec74239_3176_1_1309 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_3176_1_1043 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec74239_3176_1_121 P) ec74239_3176_1_45) (Nat.add ec74239_3176_1_753 ec74239_3176_1_786) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1259 P C (ec74239_3176_1_1196 P C)

theorem ec74239_3176_1_1318 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 63759253825652) ec74239_3176_1_647 (ec74239_3176_1_1041 P C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec74239_3176_1_322 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec74239_3176_1_647 ec74239_3176_1_303) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1042 P C ec74239_3176_1_303 (ec74239_3176_1_322 P) (ec74239_3176_1_862 P) (ec74239_3176_1_1307 P C)

theorem ec74239_3176_1_1322 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_3176_1_1043 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec74239_3176_1_322 P))) (Nat.mul (nat_lit 65536) ec74239_3176_1_698) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1052 P C (ec74239_3176_1_322 P) ec74239_3176_1_698 (nat_lit 65536) (ec74239_3176_1_1318 P C)

theorem ec74239_3176_1_1324 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 63759253825652) ec74239_3176_1_647 (ec74239_3176_1_1041 P C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec74239_3176_1_36) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec74239_3176_1_647 ec74239_3176_1_288) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1042 P C ec74239_3176_1_288 ec74239_3176_1_36 (ec74239_3176_1_848 P) (ec74239_3176_1_1316 P C)

theorem ec74239_3176_1_1328 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_3176_1_1043 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec74239_3176_1_309 P) ec74239_3176_1_135) ec74239_3176_1_813 → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec74239_3176_1_322 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec74239_3176_1_309 P) ec74239_3176_1_135) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.add ec74239_3176_1_714 ec74239_3176_1_813) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1051 P C (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec74239_3176_1_322 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec74239_3176_1_309 P) ec74239_3176_1_135) ec74239_3176_1_714 ec74239_3176_1_813 (ec74239_3176_1_1322 P C)

theorem ec74239_3176_1_1329 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 63759253825652) ec74239_3176_1_647 (ec74239_3176_1_1041 P C)) ec74239_3176_1_39 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_3176_1_647 ec74239_3176_1_268) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1046 P C ec74239_3176_1_268 ec74239_3176_1_39 (ec74239_3176_1_837 P) (ec74239_3176_1_1325 P C)

theorem ec74239_3176_1_1330 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 63759253825652) ec74239_3176_1_647 (ec74239_3176_1_1041 P C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec74239_3176_1_39) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec74239_3176_1_647 ec74239_3176_1_268) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1042 P C ec74239_3176_1_268 ec74239_3176_1_39 (ec74239_3176_1_837 P) (ec74239_3176_1_1325 P C)

theorem ec74239_3176_1_1337 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_3176_1_1043 P C) ec74239_3176_1_366 ec74239_3176_1_671 → @Eq.{1} Real ec74239_3176_1_366 ec74239_3176_1_39 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.add ec74239_3176_1_687 ec74239_3176_1_671) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1049 P C ec74239_3176_1_39 ec74239_3176_1_366 ec74239_3176_1_687 ec74239_3176_1_671 (ec74239_3176_1_1330 P C)

theorem ec74239_3176_1_1341 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 63759253825652) ec74239_3176_1_647 (ec74239_3176_1_1041 P C)) (ec74239_3176_1_309 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_3176_1_647 ec74239_3176_1_188) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1046 P C ec74239_3176_1_188 (ec74239_3176_1_309 P) (ec74239_3176_1_787 P) (ec74239_3176_1_1334 P C)

theorem ec74239_3176_1_1345 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 63759253825652) ec74239_3176_1_647 (ec74239_3176_1_1041 P C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec74239_3176_1_97 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec74239_3176_1_647 ec74239_3176_1_173) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1042 P C ec74239_3176_1_173 (ec74239_3176_1_97 P) (ec74239_3176_1_759 P) (ec74239_3176_1_1342 P C)

theorem ec74239_3176_1_1346 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 63759253825652) ec74239_3176_1_647 (ec74239_3176_1_1041 P C)) (ec74239_3176_1_97 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_3176_1_647 ec74239_3176_1_173) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1046 P C ec74239_3176_1_173 (ec74239_3176_1_97 P) (ec74239_3176_1_759 P) (ec74239_3176_1_1342 P C)

theorem ec74239_3176_1_1348 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_3176_1_1043 P C) ec74239_3176_1_135 ec74239_3176_1_658 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_3176_1_1043 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec74239_3176_1_309 P) ec74239_3176_1_135) (Nat.add ec74239_3176_1_679 ec74239_3176_1_658) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1048 P C (ec74239_3176_1_309 P) ec74239_3176_1_135 ec74239_3176_1_679 ec74239_3176_1_658 (ec74239_3176_1_1341 P C)

theorem ec74239_3176_1_1350 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_3176_1_1043 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec74239_3176_1_70 ec74239_3176_1_36)) (Nat.add ec74239_3176_1_801 ec74239_3176_1_695) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1111 P C (ec74239_3176_1_1324 P C)

theorem ec74239_3176_1_1352 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 63759253825652) ec74239_3176_1_647 (ec74239_3176_1_1041 P C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec74239_3176_1_366) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec74239_3176_1_647 ec74239_3176_1_111) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1042 P C ec74239_3176_1_111 ec74239_3176_1_366 (ec74239_3176_1_672 P) (ec74239_3176_1_1347 P C)

theorem ec74239_3176_1_1353 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 63759253825652) ec74239_3176_1_647 (ec74239_3176_1_1041 P C)) ec74239_3176_1_366 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_3176_1_647 ec74239_3176_1_111) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1046 P C ec74239_3176_1_111 ec74239_3176_1_366 (ec74239_3176_1_672 P) (ec74239_3176_1_1347 P C)

theorem ec74239_3176_1_1356 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_3176_1_1043 P C) (ec74239_3176_1_61 P) ec74239_3176_1_709 → @LE.le.{0} Real Real.instLE (ec74239_3176_1_97 P) (ec74239_3176_1_61 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.add ec74239_3176_1_674 ec74239_3176_1_709) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1056 P C (ec74239_3176_1_97 P) (ec74239_3176_1_61 P) ec74239_3176_1_674 ec74239_3176_1_709 (ec74239_3176_1_1345 P C)

theorem ec74239_3176_1_1357 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_3176_1_1043 P C) ec74239_3176_1_39 ec74239_3176_1_690 → @Eq.{1} Real ec74239_3176_1_39 ec74239_3176_1_199 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.add ec74239_3176_1_873 ec74239_3176_1_690) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1049 P C ec74239_3176_1_199 ec74239_3176_1_39 ec74239_3176_1_873 ec74239_3176_1_690 (ec74239_3176_1_1350 P C)

theorem ec74239_3176_1_1361 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_3176_1_1043 P C) (ec74239_3176_1_97 P) ec74239_3176_1_673 → @LE.le.{0} Real Real.instLE ec74239_3176_1_366 (ec74239_3176_1_97 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.add ec74239_3176_1_670 ec74239_3176_1_673) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1056 P C ec74239_3176_1_366 (ec74239_3176_1_97 P) ec74239_3176_1_670 ec74239_3176_1_673 (ec74239_3176_1_1352 P C)

theorem ec74239_3176_1_1366 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_3176_1_1043 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec74239_3176_1_317)) (Nat.mul (nat_lit 594) ec74239_3176_1_662) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1052 P C ec74239_3176_1_317 ec74239_3176_1_662 (nat_lit 594) (ec74239_3176_1_1359 P C)

theorem ec74239_3176_1_1371 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_3176_1_1043 P C) ec74239_3176_1_78 ec74239_3176_1_724 → @LE.le.{0} Real Real.instLE ec74239_3176_1_329 ec74239_3176_1_78 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.add ec74239_3176_1_667 ec74239_3176_1_724) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1056 P C ec74239_3176_1_329 ec74239_3176_1_78 ec74239_3176_1_667 ec74239_3176_1_724 (ec74239_3176_1_1366 P C)

theorem ec74239_3176_1_1375 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_3176_1_1043 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec74239_3176_1_83) (Nat.mul (nat_lit 1048576) ec74239_3176_1_652) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1047 P C ec74239_3176_1_83 ec74239_3176_1_652 (nat_lit 1048576) (ec74239_3176_1_1370 P C)

theorem ec74239_3176_1_1403 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @Eq.{1} Real (ec74239_3176_1_416 P) (ec74239_3176_1_161 P ec74239_3176_1_45) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.add ec74239_3176_1_764 ec74239_3176_1_881) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1241 P C (ec74239_3176_1_1309 P C)

theorem ec74239_3176_1_1404 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.add ec74239_3176_1_764 ec74239_3176_1_881) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1403 P C ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false (ec74239_3176_1_403 P) (ec74239_3176_1_84 P) Bool.false (nat_lit 8) (nat_lit 1) (ec74239_3176_1_387 P) (@Eq.refl.{1} Bool Bool.true)).1 (ec74239_3176_1_677 P))

theorem ec74239_3176_1_1408 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.mul (Nat.succ (nat_lit 1599)) ec74239_3176_1_944) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1055 P C ec74239_3176_1_944 Bool.false (nat_lit 1599) (ec74239_3176_1_1404 P C)

theorem ec74239_3176_1_1427 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @LE.le.{0} Real Real.instLE (ec74239_3176_1_97 P) (ec74239_3176_1_61 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.add ec74239_3176_1_674 ec74239_3176_1_709) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1356 P C (ec74239_3176_1_1308 P C)

theorem ec74239_3176_1_1429 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.add ec74239_3176_1_674 ec74239_3176_1_709) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1427 P C (ec74239_3176_1_1019 P)

theorem ec74239_3176_1_1432 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.mul (Nat.succ (nat_lit 314572793599)) ec74239_3176_1_828) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1055 P C ec74239_3176_1_828 Bool.false (nat_lit 314572793599) (ec74239_3176_1_1429 P C)

theorem ec74239_3176_1_1434 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) ec74239_3176_1_945 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.add ec74239_3176_1_834 ec74239_3176_1_945) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1057 P C ec74239_3176_1_834 ec74239_3176_1_945 Bool.false Bool.false (ec74239_3176_1_1432 P C)

theorem ec74239_3176_1_1435 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @LE.le.{0} Real Real.instLE ec74239_3176_1_329 ec74239_3176_1_78 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.add ec74239_3176_1_667 ec74239_3176_1_724) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1371 P C (ec74239_3176_1_1304 P C)

theorem ec74239_3176_1_1436 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.add ec74239_3176_1_667 ec74239_3176_1_724) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1435 P C ec74239_3176_1_228

theorem ec74239_3176_1_1439 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.mul (Nat.succ (nat_lit 7372799849)) ec74239_3176_1_831) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1055 P C ec74239_3176_1_831 Bool.false (nat_lit 7372799849) (ec74239_3176_1_1436 P C)

theorem ec74239_3176_1_1440 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @Eq.{1} Real ec74239_3176_1_39 ec74239_3176_1_199 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.add ec74239_3176_1_873 ec74239_3176_1_690) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1357 P C (ec74239_3176_1_1329 P C)

theorem ec74239_3176_1_1441 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.add ec74239_3176_1_873 ec74239_3176_1_690) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1440 P C ec74239_3176_1_227

theorem ec74239_3176_1_1442 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @Eq.{1} Real ec74239_3176_1_366 ec74239_3176_1_39 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.add ec74239_3176_1_687 ec74239_3176_1_671) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1337 P C (ec74239_3176_1_1353 P C)

theorem ec74239_3176_1_1443 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.add ec74239_3176_1_687 ec74239_3176_1_671) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1442 P C ec74239_3176_1_540

theorem ec74239_3176_1_1445 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.mul (Nat.succ (nat_lit 314572793599)) ec74239_3176_1_930) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1055 P C ec74239_3176_1_930 Bool.false (nat_lit 314572793599) (ec74239_3176_1_1441 P C)

theorem ec74239_3176_1_1446 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.mul (Nat.succ (nat_lit 314572793599)) ec74239_3176_1_820) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1055 P C ec74239_3176_1_820 Bool.false (nat_lit 314572793599) (ec74239_3176_1_1443 P C)

theorem ec74239_3176_1_1447 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) ec74239_3176_1_934 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.add ec74239_3176_1_823 ec74239_3176_1_934) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1057 P C ec74239_3176_1_823 ec74239_3176_1_934 Bool.false Bool.false (ec74239_3176_1_1446 P C)

theorem ec74239_3176_1_1448 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @LE.le.{0} Real Real.instLE ec74239_3176_1_366 (ec74239_3176_1_97 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.add ec74239_3176_1_670 ec74239_3176_1_673) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1361 P C (ec74239_3176_1_1346 P C)

theorem ec74239_3176_1_1449 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.add ec74239_3176_1_670 ec74239_3176_1_673) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1448 P C (ec74239_3176_1_1016 P)

theorem ec74239_3176_1_1450 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.mul (Nat.succ (nat_lit 314572793599)) ec74239_3176_1_814) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1055 P C ec74239_3176_1_814 Bool.false (nat_lit 314572793599) (ec74239_3176_1_1449 P C)

theorem ec74239_3176_1_1452 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) ec74239_3176_1_891 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.add ec74239_3176_1_818 ec74239_3176_1_891) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1057 P C ec74239_3176_1_818 ec74239_3176_1_891 Bool.false Bool.true (ec74239_3176_1_1450 P C)

theorem ec74239_3176_1_1453 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_3176_1_1043 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec74239_3176_1_309 P) ec74239_3176_1_135) (Nat.add ec74239_3176_1_679 ec74239_3176_1_658) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1348 P C (ec74239_3176_1_1375 P C)

theorem ec74239_3176_1_1455 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.add ec74239_3176_1_875 ec74239_3176_1_657) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1454 P C ((ec74239_3176_1_392 P).2.2.2.2.2.2.2.2.2.2.1 ((ec74239_3176_1_392 P).1 (ec74239_3176_1_677 P) (ec74239_3176_1_1021 P)))

theorem ec74239_3176_1_1456 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.mul (Nat.succ (nat_lit 1599)) ec74239_3176_1_926) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1055 P C ec74239_3176_1_926 Bool.false (nat_lit 1599) (ec74239_3176_1_1455 P C)

theorem ec74239_3176_1_1467 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec74239_3176_1_322 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec74239_3176_1_309 P) ec74239_3176_1_135) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.add ec74239_3176_1_714 ec74239_3176_1_813) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1328 P C (ec74239_3176_1_1453 P C)

theorem ec74239_3176_1_1468 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.add ec74239_3176_1_714 ec74239_3176_1_813) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1467 P C ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec74239_3176_1_309 P)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules (ec74239_3176_1_4 P) ec74239_3176_1_47 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 150))).1)

theorem ec74239_3176_1_1469 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.mul (Nat.succ (nat_lit 15999)) ec74239_3176_1_887) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1055 P C ec74239_3176_1_887 Bool.true (nat_lit 15999) (ec74239_3176_1_1468 P C)

theorem ec74239_3176_1_1473 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.add ec74239_3176_1_834 ec74239_3176_1_945) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1434 P C (ec74239_3176_1_1408 P C)

theorem ec74239_3176_1_1483 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), Not (@LE.le.{0} Real Real.instLE (ec74239_3176_1_542 P C) (ec74239_3176_1_54 P C)) → False :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (h : Not (@LE.le.{0} Real Real.instLE (ec74239_3176_1_542 P C) (ec74239_3176_1_54 P C))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 388212548) ec74239_3176_1_327 (ec74239_3176_1_884 P) (Nat.add ec74239_3176_1_959 ec74239_3176_1_962) (ec74239_3176_1_1224 P (ec74239_3176_1_1165 P (ec74239_3176_1_907 P ec74239_3176_1_645 ec74239_3176_1_832 Bool.false Bool.false (ec74239_3176_1_910 P ec74239_3176_1_636 Bool.false (nat_lit 1913599) (ec74239_3176_1_913 P (ec74239_3176_1_97 P) (ec74239_3176_1_61 P) ec74239_3176_1_413 ec74239_3176_1_430 (ec74239_3176_1_902 P ec74239_3176_1_156 (ec74239_3176_1_97 P) (ec74239_3176_1_729 P) (ec74239_3176_1_1062 P)) (ec74239_3176_1_1061 P) (ec74239_3176_1_1019 P))) (ec74239_3176_1_907 P ec74239_3176_1_639 ec74239_3176_1_745 Bool.false Bool.false (ec74239_3176_1_910 P ec74239_3176_1_632 Bool.false (nat_lit 6399) (ec74239_3176_1_913 P (ec74239_3176_1_322 P) (ec74239_3176_1_37 P) ec74239_3176_1_373 ec74239_3176_1_442 (ec74239_3176_1_902 P ec74239_3176_1_68 (ec74239_3176_1_322 P) ec74239_3176_1_481 (ec74239_3176_1_1067 P)) (ec74239_3176_1_904 P ec74239_3176_1_252 (ec74239_3176_1_37 P) (ec74239_3176_1_790 P) (ec74239_3176_1_1040 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec74239_3176_1_309 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec74239_3176_1_35 P) (ec74239_3176_1_1020 P)))) (ec74239_3176_1_910 P ec74239_3176_1_738 Bool.false (nat_lit 6399) (ec74239_3176_1_1089 P (ec74239_3176_1_41 (nat_lit 7) (nat_lit 0) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec74239_3176_1_4 P) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec74239_3176_1_309 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec74239_3176_1_1020 P) (ec74239_3176_1_35 P)) (ec74239_3176_1_1177 P C (ec74239_3176_1_1478 P C ec74239_3176_1_969 ec74239_3176_1_1000 Bool.true Bool.true (ec74239_3176_1_1478 P C ec74239_3176_1_850 ec74239_3176_1_925 Bool.true Bool.false (ec74239_3176_1_1478 P C ec74239_3176_1_689 ec74239_3176_1_772 Bool.true Bool.true (ec74239_3176_1_1151 P C (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.false (ec74239_3176_1_1479 P C) (ec74239_3176_1_1475 P C) (ec74239_3176_1_1480 P C h) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec74239_3176_1_1477 P C) (ec74239_3176_1_1479 P C) (ec74239_3176_1_1482 P C h) (ec74239_3176_1_1474 P C)))) (ec74239_3176_1_1208 P C)) (ec74239_3176_1_1212 P C)) (ec74239_3176_1_1239 P C (ec74239_3176_1_1478 P C ec74239_3176_1_872 ec74239_3176_1_854 Bool.false Bool.true (ec74239_3176_1_1478 P C ec74239_3176_1_803 ec74239_3176_1_675 Bool.false Bool.false (ec74239_3176_1_1163 P C (ec74239_3176_1_544 P C (ec74239_3176_1_1481 P C h))) (ec74239_3176_1_1161 P C (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec74239_3176_1_1477 P C) (ec74239_3176_1_1479 P C) (ec74239_3176_1_1474 P C) (ec74239_3176_1_1482 P C h)))) (ec74239_3176_1_1478 P C ec74239_3176_1_797 ec74239_3176_1_664 Bool.false Bool.true (ec74239_3176_1_1191 P C ((ec74239_3176_1_1476 P C).2.2.2.2.2.2.1 (ec74239_3176_1_1482 P C h))) (ec74239_3176_1_1238 P C))))))))))))) (@Eq.refl.{1} Bool Bool.true)

theorem ec74239_3176_1_1484 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @LE.le.{0} Real Real.instLE (ec74239_3176_1_542 P C) (ec74239_3176_1_54 P C) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @Classical.byContradiction (@LE.le.{0} Real Real.instLE (ec74239_3176_1_542 P C) (ec74239_3176_1_54 P C)) (ec74239_3176_1_1483 P C)

theorem ec74239_3176_1_1485 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @Eq.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P) → @LE.le.{0} Real Real.instLE (ec74239_3176_1_114 (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P ec74239_3176_1_306) (ec74239_3176_1_72 P C)) (ec74239_3176_1_42 P C i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (e : @Eq.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P)) ↦ @ec74239_3176_1_475 P C i (@LE.le.{0} Real Real.instLE (ec74239_3176_1_114 (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P ec74239_3176_1_306) (ec74239_3176_1_72 P C)) (ec74239_3176_1_54 P C)) (@id.{0} (@Eq.{1} Prop (@LE.le.{0} Real Real.instLE (ec74239_3176_1_114 (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P ec74239_3176_1_306) (ec74239_3176_1_72 P C)) (ec74239_3176_1_42 P C i)) (@LE.le.{0} Real Real.instLE (ec74239_3176_1_114 (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P ec74239_3176_1_306) (ec74239_3176_1_72 P C)) (ec74239_3176_1_54 P C))) (@congrArg.{1, 1} (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) Prop i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P) (fun (_a : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ @LE.le.{0} Real Real.instLE (ec74239_3176_1_114 (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P ec74239_3176_1_306) (ec74239_3176_1_72 P C)) (ec74239_3176_1_31 P C _a)) e)) (ec74239_3176_1_1484 P C)

theorem ec74239_3176_1_1486 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), (Not (@Eq.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P)) → @LE.le.{0} Real Real.instLE (ec74239_3176_1_114 (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P ec74239_3176_1_306) (ec74239_3176_1_72 P C)) (ec74239_3176_1_42 P C i)) → @LE.le.{0} Real Real.instLE (ec74239_3176_1_114 (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P ec74239_3176_1_306) (ec74239_3176_1_72 P C)) (ec74239_3176_1_42 P C i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ @dite.{0} (@LE.le.{0} Real Real.instLE (ec74239_3176_1_114 (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P ec74239_3176_1_306) (ec74239_3176_1_72 P C)) (ec74239_3176_1_42 P C i)) (@Eq.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P)) (ec74239_3176_1_107 P i) (ec74239_3176_1_1485 P C i)

theorem ec74239_3176_1_1487 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.add ec74239_3176_1_941 ec74239_3176_1_928) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1415 P C (ec74239_3176_1_1456 P C)

theorem ec74239_3176_1_1488 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) ec74239_3176_1_988 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.add ec74239_3176_1_995 ec74239_3176_1_988) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1057 P C ec74239_3176_1_995 ec74239_3176_1_988 Bool.false Bool.false (ec74239_3176_1_1487 P C)

theorem ec74239_3176_1_1489 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.add ec74239_3176_1_841 ec74239_3176_1_835) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1423 P C (ec74239_3176_1_1439 P C)

theorem ec74239_3176_1_1490 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.add ec74239_3176_1_823 ec74239_3176_1_934) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1447 P C (ec74239_3176_1_1445 P C)

theorem ec74239_3176_1_1491 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) ec74239_3176_1_946 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.add ec74239_3176_1_966 ec74239_3176_1_946) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1057 P C ec74239_3176_1_966 ec74239_3176_1_946 Bool.false Bool.false (ec74239_3176_1_1490 P C)

theorem ec74239_3176_1_1495 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.add ec74239_3176_1_818 ec74239_3176_1_891) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1452 P C (ec74239_3176_1_1469 P C)

theorem ec74239_3176_1_1496 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) ec74239_3176_1_972 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.add ec74239_3176_1_957 ec74239_3176_1_972) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1057 P C ec74239_3176_1_957 ec74239_3176_1_972 Bool.true Bool.false (ec74239_3176_1_1495 P C)

theorem ec74239_3176_1_1498 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.add ec74239_3176_1_966 ec74239_3176_1_946) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1491 P C (ec74239_3176_1_1489 P C)

theorem ec74239_3176_1_1499 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) ec74239_3176_1_1004 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.add ec74239_3176_1_1001 ec74239_3176_1_1004) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1057 P C ec74239_3176_1_1001 ec74239_3176_1_1004 Bool.false Bool.true (ec74239_3176_1_1498 P C)

theorem ec74239_3176_1_1500 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.add ec74239_3176_1_957 ec74239_3176_1_972) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1496 P C (ec74239_3176_1_1473 P C)

theorem ec74239_3176_1_1502 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.add ec74239_3176_1_1001 ec74239_3176_1_1004) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1499 P C (ec74239_3176_1_1500 P C)

theorem ec74239_3176_1_1503 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) ec74239_3176_1_1060 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.add ec74239_3176_1_1034 ec74239_3176_1_1060) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1057 P C ec74239_3176_1_1034 ec74239_3176_1_1060 Bool.true Bool.false (ec74239_3176_1_1502 P C)

theorem ec74239_3176_1_1507 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1055 P C

theorem ec74239_3176_1_1512 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1057 P C

theorem ec74239_3176_1_1517 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), Not (@LE.le.{0} Real Real.instLE (ec74239_3176_1_542 P C) (ec74239_3176_1_742 P C)) → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec74239_3176_1_1513 P C) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (h : Not (@LE.le.{0} Real Real.instLE (ec74239_3176_1_542 P C) (ec74239_3176_1_742 P C))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec74239_3176_1_1508 P C) (ec74239_3176_1_1513 P C) ((ec74239_3176_1_1505 P C).1 ((ec74239_3176_1_1515 P C).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec74239_3176_1_304 P) (ec74239_3176_1_1024 P)) ((ec74239_3176_1_1510 P C).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec74239_3176_1_319 P) (ec74239_3176_1_320 P)) ((ec74239_3176_1_1506 P C).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec74239_3176_1_34 P C)).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (ec74239_3176_1_622 P))))) ((ec74239_3176_1_421 P).2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 36) ec74239_3176_1_62 (ec74239_3176_1_517 P) ec74239_3176_1_420 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec74239_3176_1_403 P) (nat_lit 0) ec74239_3176_1_99 (ec74239_3176_1_564 P) (ec74239_3176_1_877 P) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (ec74239_3176_1_691 P Bool.false Bool.false (ec74239_3176_1_633 P Bool.false (nat_lit 7) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec74239_3176_1_557 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec74239_3176_1_84 P) (nat_lit 0) ec74239_3176_1_169 (ec74239_3176_1_565 P) (ec74239_3176_1_804 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec74239_3176_1_22 P)).1)) (ec74239_3176_1_992 P))))) (ec74239_3176_1_1516 P C h)

theorem ec74239_3176_1_1518 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), Not (@LE.le.{0} Real Real.instLE (ec74239_3176_1_542 P C) (ec74239_3176_1_742 P C)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_3176_1_514 P) (ec74239_3176_1_72 P C)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (h : Not (@LE.le.{0} Real Real.instLE (ec74239_3176_1_542 P C) (ec74239_3176_1_742 P C))) ↦ (ec74239_3176_1_1504 P C).1 ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec74239_3176_1_426 P) (ec74239_3176_1_84 P)).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec74239_3176_1_332 P) (ec74239_3176_1_433 P) (ec74239_3176_1_1021 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec74239_3176_1_433 P) (ec74239_3176_1_332 P) (ec74239_3176_1_720 P))) (ec74239_3176_1_677 P)) (ec74239_3176_1_133 P C (ec74239_3176_1_918 P C (ec74239_3176_1_1517 P C h)))

theorem ec74239_3176_1_1519 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), Not (@LE.le.{0} Real Real.instLE (ec74239_3176_1_542 P C) (ec74239_3176_1_742 P C)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_3176_1_81 P C) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (h : Not (@LE.le.{0} Real Real.instLE (ec74239_3176_1_542 P C) (ec74239_3176_1_742 P C))) ↦ (ec74239_3176_1_182 P C).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec74239_3176_1_1511 P C) (ec74239_3176_1_1514 P C) (ec74239_3176_1_1518 P C h) (ec74239_3176_1_1509 P C)) (ec74239_3176_1_622 P)

theorem ec74239_3176_1_1520 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), Not (@LE.le.{0} Real Real.instLE (ec74239_3176_1_542 P C) (ec74239_3176_1_742 P C)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_3176_1_319 P) (ec74239_3176_1_274 P C)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (h : Not (@LE.le.{0} Real Real.instLE (ec74239_3176_1_542 P C) (ec74239_3176_1_742 P C))) ↦ (ec74239_3176_1_452 P C).1 (ec74239_3176_1_320 P) (ec74239_3176_1_1519 P C h)

theorem ec74239_3176_1_1521 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), Not (@LE.le.{0} Real Real.instLE (ec74239_3176_1_542 P C) (ec74239_3176_1_742 P C)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_3176_1_292 P) (ec74239_3176_1_485 P C)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (h : Not (@LE.le.{0} Real Real.instLE (ec74239_3176_1_542 P C) (ec74239_3176_1_742 P C))) ↦ (ec74239_3176_1_613 P C).1 (ec74239_3176_1_1024 P) (ec74239_3176_1_1520 P C h)

theorem ec74239_3176_1_1522 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), Not (@LE.le.{0} Real Real.instLE (ec74239_3176_1_542 P C) (ec74239_3176_1_742 P C)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_3176_1_635 P C) (ec74239_3176_1_429 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (h : Not (@LE.le.{0} Real Real.instLE (ec74239_3176_1_542 P C) (ec74239_3176_1_742 P C))) ↦ (ec74239_3176_1_735 P C).1 (ec74239_3176_1_1521 P C h) ((ec74239_3176_1_421 P).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 36) ec74239_3176_1_62 (ec74239_3176_1_517 P) ec74239_3176_1_420 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec74239_3176_1_403 P) (nat_lit 0) ec74239_3176_1_99 (ec74239_3176_1_564 P) (ec74239_3176_1_877 P) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec74239_3176_1_691 P Bool.true Bool.false (ec74239_3176_1_633 P Bool.true (nat_lit 7) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec74239_3176_1_557 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec74239_3176_1_84 P) (nat_lit 0) ec74239_3176_1_169 (ec74239_3176_1_565 P) (ec74239_3176_1_804 P) (ec74239_3176_1_677 P))) (ec74239_3176_1_992 P))))

theorem ec74239_3176_1_1523 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), Not (@LE.le.{0} Real Real.instLE (ec74239_3176_1_542 P C) (ec74239_3176_1_742 P C)) → False :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (h : Not (@LE.le.{0} Real Real.instLE (ec74239_3176_1_542 P C) (ec74239_3176_1_742 P C))) ↦ ec74239_3176_1_1095 P C (ec74239_3176_1_1097 P C (ec74239_3176_1_1512 P C ec74239_3176_1_1026 ec74239_3176_1_1038 Bool.true Bool.false (ec74239_3176_1_1512 P C ec74239_3176_1_990 ec74239_3176_1_1002 Bool.true Bool.false (ec74239_3176_1_1512 P C ec74239_3176_1_920 ec74239_3176_1_937 Bool.true Bool.true (ec74239_3176_1_1512 P C ec74239_3176_1_853 ec74239_3176_1_665 Bool.true Bool.true (ec74239_3176_1_1507 P C ec74239_3176_1_849 Bool.true (nat_lit 1599) (ec74239_3176_1_1406 P C (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.false (ec74239_3176_1_1508 P C) (ec74239_3176_1_1513 P C) (ec74239_3176_1_1516 P C h) (ec74239_3176_1_1522 P C h)))) (ec74239_3176_1_1385 P C)) (ec74239_3176_1_1492 P C)) (ec74239_3176_1_1494 P C)) (ec74239_3176_1_1501 P C)) (ec74239_3176_1_1503 P C (ec74239_3176_1_1512 P C ec74239_3176_1_1012 ec74239_3176_1_1030 Bool.false Bool.false (ec74239_3176_1_1488 P C (ec74239_3176_1_1512 P C ec74239_3176_1_935 ec74239_3176_1_878 Bool.false Bool.false (ec74239_3176_1_1507 P C ec74239_3176_1_931 Bool.false (nat_lit 1599) (ec74239_3176_1_1451 P C (ec74239_3176_1_544 P C (ec74239_3176_1_1517 P C h)))) (ec74239_3176_1_1507 P C ec74239_3176_1_876 Bool.false (nat_lit 1599) (ec74239_3176_1_1333 P C (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec74239_3176_1_1511 P C) (ec74239_3176_1_1514 P C) (ec74239_3176_1_1509 P C) (ec74239_3176_1_1518 P C h)))))) (ec74239_3176_1_1512 P C ec74239_3176_1_996 ec74239_3176_1_1006 Bool.false Bool.false (ec74239_3176_1_1512 P C ec74239_3176_1_923 ec74239_3176_1_950 Bool.false Bool.false (ec74239_3176_1_1507 P C ec74239_3176_1_922 Bool.false (nat_lit 1599) (ec74239_3176_1_1464 P C ((ec74239_3176_1_1504 P C).2.2.2.2.2.2.2.2.2.2.1 (ec74239_3176_1_1518 P C h)))) (ec74239_3176_1_1507 P C ec74239_3176_1_949 Bool.false (nat_lit 1599) (ec74239_3176_1_1326 P C ((ec74239_3176_1_1506 P C).2.2.2.2.2.2.1 (ec74239_3176_1_1519 P C h))))) (ec74239_3176_1_1512 P C ec74239_3176_1_948 ec74239_3176_1_993 Bool.false Bool.false (ec74239_3176_1_1507 P C ec74239_3176_1_947 Bool.false (nat_lit 1599) (ec74239_3176_1_1402 P C ((ec74239_3176_1_1510 P C).2.2.2.2.2.2.1 (ec74239_3176_1_1520 P C h)))) (ec74239_3176_1_1512 P C ec74239_3176_1_939 ec74239_3176_1_929 Bool.false Bool.false (ec74239_3176_1_1507 P C ec74239_3176_1_938 Bool.false (nat_lit 1599) (ec74239_3176_1_1425 P C ((ec74239_3176_1_1515 P C).2.2.2.2.2.2.1 (ec74239_3176_1_1521 P C h)))) (ec74239_3176_1_1507 P C ec74239_3176_1_927 Bool.false (nat_lit 1599) (ec74239_3176_1_1457 P C ((ec74239_3176_1_1505 P C).2.2.2.2.2.2.1 (ec74239_3176_1_1522 P C h)))))))))) (@Eq.refl.{1} Bool Bool.true)

theorem ec74239_3176_1_1524 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @LE.le.{0} Real Real.instLE (ec74239_3176_1_542 P C) (ec74239_3176_1_742 P C) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @Classical.byContradiction (@LE.le.{0} Real Real.instLE (ec74239_3176_1_542 P C) (ec74239_3176_1_742 P C)) (ec74239_3176_1_1523 P C)

theorem ec74239_3176_1_1531 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), Not (@Eq.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P)) → @LE.le.{0} Real Real.instLE (ec74239_3176_1_114 (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P ec74239_3176_1_306) (ec74239_3176_1_72 P C)) (ec74239_3176_1_42 P C i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (e : Not (@Eq.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P))) ↦ @ec74239_3176_1_475 P C i (@LE.le.{0} Real Real.instLE (ec74239_3176_1_114 (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P ec74239_3176_1_306) (ec74239_3176_1_72 P C)) (ec74239_3176_1_1530 P C i)) (@id.{0} (@Eq.{1} Prop (@LE.le.{0} Real Real.instLE (ec74239_3176_1_114 (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P ec74239_3176_1_306) (ec74239_3176_1_72 P C)) (ec74239_3176_1_1528 P C i)) (@LE.le.{0} Real Real.instLE (ec74239_3176_1_114 (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P ec74239_3176_1_306) (ec74239_3176_1_72 P C)) (ec74239_3176_1_1530 P C i))) (@ec74239_3176_1_15 (ec74239_3176_1_1528 P C i) (ec74239_3176_1_1530 P C i) (fun (_a : Real) ↦ @LE.le.{0} Real Real.instLE (ec74239_3176_1_114 (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P ec74239_3176_1_306) (ec74239_3176_1_72 P C)) _a) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup.rate.eq_1 P C i))) (@Eq.mpr.{0} (@LE.le.{0} Real Real.instLE (ec74239_3176_1_114 (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P ec74239_3176_1_306) (ec74239_3176_1_72 P C)) (ec74239_3176_1_1530 P C i)) (@LE.le.{0} Real Real.instLE (ec74239_3176_1_114 (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P ec74239_3176_1_306) (ec74239_3176_1_72 P C)) (ec74239_3176_1_165 (ec74239_3176_1_179 P (ec74239_3176_1_1529 P C i)) (ec74239_3176_1_403 P))) (@id.{0} (@Eq.{1} Prop (@LE.le.{0} Real Real.instLE (ec74239_3176_1_114 (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P ec74239_3176_1_306) (ec74239_3176_1_72 P C)) (ec74239_3176_1_1530 P C i)) (@LE.le.{0} Real Real.instLE (ec74239_3176_1_114 (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P ec74239_3176_1_306) (ec74239_3176_1_72 P C)) (ec74239_3176_1_165 (ec74239_3176_1_179 P (ec74239_3176_1_1529 P C i)) (ec74239_3176_1_403 P)))) (@ec74239_3176_1_15 (ec74239_3176_1_79 P C i) (ec74239_3176_1_1529 P C i) (fun (_a : Real) ↦ @LE.le.{0} Real Real.instLE (ec74239_3176_1_114 (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P ec74239_3176_1_306) (ec74239_3176_1_72 P C)) (ec74239_3176_1_165 (ec74239_3176_1_179 P _a) (ec74239_3176_1_403 P))) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.height.eq_1 P (ec74239_3176_1_34 P C) i))) (@Eq.mpr.{0} (@LE.le.{0} Real Real.instLE (ec74239_3176_1_114 (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P ec74239_3176_1_306) (ec74239_3176_1_72 P C)) (ec74239_3176_1_165 (ec74239_3176_1_179 P (ec74239_3176_1_1529 P C i)) (ec74239_3176_1_403 P))) (@LE.le.{0} Real Real.instLE (ec74239_3176_1_114 (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P ec74239_3176_1_306) (ec74239_3176_1_72 P C)) (ec74239_3176_1_165 (ec74239_3176_1_179 P (ec74239_3176_1_1527 P C)) (ec74239_3176_1_403 P))) (@id.{0} (@Eq.{1} Prop (@LE.le.{0} Real Real.instLE (ec74239_3176_1_114 (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P ec74239_3176_1_306) (ec74239_3176_1_72 P C)) (ec74239_3176_1_165 (ec74239_3176_1_179 P (ec74239_3176_1_1529 P C i)) (ec74239_3176_1_403 P))) (@LE.le.{0} Real Real.instLE (ec74239_3176_1_114 (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P ec74239_3176_1_306) (ec74239_3176_1_72 P C)) (ec74239_3176_1_165 (ec74239_3176_1_179 P (ec74239_3176_1_1527 P C)) (ec74239_3176_1_403 P)))) (@ec74239_3176_1_15 (@ite.{1} Real (@Eq.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P)) (ec74239_3176_1_1525 P i) (ec74239_3176_1_1526 P C) (ec74239_3176_1_1527 P C)) (ec74239_3176_1_1527 P C) (fun (_a : Real) ↦ @LE.le.{0} Real Real.instLE (ec74239_3176_1_114 (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P ec74239_3176_1_306) (ec74239_3176_1_72 P C)) (ec74239_3176_1_165 (ec74239_3176_1_179 P _a) (ec74239_3176_1_403 P))) (@if_neg.{1} (@Eq.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P)) (ec74239_3176_1_1525 P i) e Real (ec74239_3176_1_1526 P C) (ec74239_3176_1_1527 P C)))) (ec74239_3176_1_1524 P C)))

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma rate_lo (i : Label P) : span P 220 * C.q ≤ C.rate i := by
  exact (ec74239_3176_1_1486 P C i (ec74239_3176_1_1531 P C i))

lemma rate_pos (i : Label P) : 0 < C.rate i :=
  (mul_pos (span_pos P _) (Nat.cast_pos.mpr C.q_pos)).trans_le (C.rate_lo i)

end Setup

variable {P} {ι : Type} [Fintype ι]

variable {x y z : ι → Mask P} {R S : Matrix ι ι ℤ} {d e : ℝ} {C : Setup P} {i : Label P}

theorem transport_mono (t : BoundedTransport C i x y R d) (h : d ≤ e) :
    BoundedTransport C i x y R e :=
  t.mono (mul_le_mul_of_nonneg_right h (C.rate_pos i).le) h

theorem transport_one [DecidableEq ι]
    (h : (Nat.card {j // x j ≠ y j} : ℝ) ≤ d * Fintype.card ι) :
    BoundedTransport C i x y 1 d := by
  have base := Good.one C.W h
  refine ⟨base.det_ne, fun j => ?_, base.leaks⟩
  have : Nonempty ι := ⟨j⟩
  have hd := nonneg_of_mul_nonneg_left ((Nat.cast_nonneg _).trans h)
    (Nat.cast_pos.mpr Fintype.card_pos)
  exact base.row.mono (mul_nonneg hd (C.rate_pos i).le) j

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_TransportFamilies
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instIsOrderedAddMonoid _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderZ _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFiniteSubtypePlaceEqOptionPrimesBase _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom.instFiniteConfig _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.instFiniteConfig _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Congruent families of transport matrices

Each helper matrix must agree with the target modulo `C.modulus i`.
The leakage bound is common to all labels. The height allowance
scales with the rate at each label.

These conditions are preserved by composition, reindexing, forming
block diagonal matrices and translating the masks on the left.
-/

section

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
open OAI.NumberTheory.ABC.Transport OAI.NumberTheory.ABC.Decoder

variable {P : ProbeParameters} {ι κ : Type} [Fintype ι] [Fintype κ] {C : Setup P}

namespace CongruentTransport

variable {x y z : Label P → ι → Mask P} {l l' : ℝ}

theorem mono (t : CongruentTransport C x y l) (hl : l ≤ l') :
    CongruentTransport C x y l' := by
  obtain ⟨_, g, c⟩ := t
  exact ⟨_, fun i => transport_mono (g i) hl, c⟩

/-- Two lists that match give transport after deterministic postprocessing of
the masks. A single matrix works in all scenarios even when the postprocessing
varies with the scenario. -/
theorem of_match (C : Setup P) {A : Type} {x y : ι → A}
    (hm : Match x y l) (f : Label P → A → Mask P) :
    CongruentTransport C (fun i => f i ∘ x) (fun i => f i ∘ y) l := by
  classical
  obtain ⟨e, he⟩ := hm
  have t : CongruentTransport C (fun i => f i ∘ x) (fun i => (f i ∘ y) ∘ e) l := by
    refine ⟨fun _ => 1, fun i => transport_one ?_, fun _ => rfl⟩
    refine le_trans (Nat.cast_le.mpr ?_) he
    exact Nat.card_mono (Set.toFinite _)
      (fun j hj h => hj (congrArg (f i) h))
  simpa [Function.comp_assoc] using t.reindex (.refl _) e.symm

end CongruentTransport
end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_FoldableTransport
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderZ _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Simultaneous transport between encoded lists

Each label has a mask encoding with an extra index for padding. A list
indexed by `ι` gives an encoded list indexed by `ι × B`, where `B` indexes
the padding. We require congruent transports in both directions even
after arbitrary left translation of the input lists before encoding.
The construction is compatible with independent transports on blocks.
-/

section

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
open OAI.NumberTheory.ABC.Transport OAI.NumberTheory.ABC.Decoder

variable {P : ProbeParameters} {B ι κ : Type} [Fintype ι] [Fintype κ] [Fintype B]
  {C : Setup P} {f : Label P → Mask P → B → Mask P}
  {x y z : ι → Mask P} {l l' : ℝ}

namespace FoldableTransport

theorem mono (t : FoldableTransport C f x y l) (hl : l ≤ l') :
    FoldableTransport C f x y l' :=
  ⟨fun u => (t.forward u).mono hl, fun u => (t.backward u).mono hl⟩

/-- Matching is automatically respected by all encodings. -/
theorem of_match (hm : Match x y l) : FoldableTransport C f x y l :=
  ⟨fun u => CongruentTransport.batch_right fun b => CongruentTransport.of_match C hm
     (fun i g => f i (u * g) b),
   fun u => CongruentTransport.batch_right fun b => CongruentTransport.of_match C hm.symm
     (fun i g => f i (u * g) b)⟩

theorem refl : FoldableTransport C f x x 0 :=
  of_match ⟨.refl _, by simp⟩

/-- Align two realizations of the same list. -/
theorem align {p q : κ → ι} (hp : EvenFibers p) (hq : EvenFibers q) :
    FoldableTransport C f (x ∘ p) (x ∘ q) 0 := by
  obtain ⟨e, he⟩ := hp.exists_perm hq
  exact of_match ⟨e, by simp [he]⟩

end FoldableTransport
end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_HermiteCost
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderZ _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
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

theorem ec85815_2805_1_97 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec85815_2805_1_7 P) ec85815_2805_1_40)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec85815_2805_1_40 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_2805_1_7 P))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec85815_2805_1_7 P) ec85815_2805_1_40 (@Eq.refl.{1} Bool Bool.true)).2.2.1

theorem ec85815_2805_1_125 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (@Neg.neg.{0} Real Real.instNeg (ec85815_2805_1_116 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_2805_1_116 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.neg_rule (ec85815_2805_1_116 P)

@[reducible] noncomputable def ec85815_2805_1_193 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_2805_1_190

@[reducible] noncomputable def ec85815_2805_1_194 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_2805_1_190

@[reducible] noncomputable def ec85815_2805_1_197 :
    Nat :=
  ec85815_2805_1_193 (nat_lit 1)

@[reducible] noncomputable def ec85815_2805_1_206 :
    Nat :=
  ec85815_2805_1_194 ec85815_2805_1_3

@[reducible] noncomputable def ec85815_2805_1_208 :
    Nat :=
  ec85815_2805_1_193 ec85815_2805_1_3

@[reducible] noncomputable def ec85815_2805_1_214 :
    Nat :=
  ec85815_2805_1_194 ec85815_2805_1_30

@[reducible] noncomputable def ec85815_2805_1_231 :
    Nat :=
  ec85815_2805_1_193 ec85815_2805_1_94

@[reducible] noncomputable def ec85815_2805_1_236 :
    Nat :=
  ec85815_2805_1_193 ec85815_2805_1_98

@[reducible] noncomputable def ec85815_2805_1_241 :
    Nat :=
  ec85815_2805_1_194 ec85815_2805_1_100

@[reducible] noncomputable def ec85815_2805_1_246 :
    Nat :=
  ec85815_2805_1_194 ec85815_2805_1_112

@[reducible] noncomputable def ec85815_2805_1_250 :
    Nat :=
  ec85815_2805_1_194 ec85815_2805_1_121

@[reducible] noncomputable def ec85815_2805_1_251 :
    Nat :=
  Nat.mul (nat_lit 230) ec85815_2805_1_246

@[reducible] noncomputable def ec85815_2805_1_252 :
    Nat :=
  ec85815_2805_1_193 ec85815_2805_1_121

@[reducible] noncomputable def ec85815_2805_1_258 :
    Nat :=
  ec85815_2805_1_193 ec85815_2805_1_134

@[reducible] noncomputable def ec85815_2805_1_259 :
    Nat :=
  Nat.mul (nat_lit 6) ec85815_2805_1_250

@[reducible] noncomputable def ec85815_2805_1_260 :
    Nat :=
  ec85815_2805_1_194 ec85815_2805_1_134

@[reducible] noncomputable def ec85815_2805_1_263 :
    Nat :=
  ec85815_2805_1_194 ec85815_2805_1_145

@[reducible] noncomputable def ec85815_2805_1_273 :
    Nat :=
  Nat.mul (nat_lit 6) ec85815_2805_1_263

@[reducible] noncomputable def ec85815_2805_1_279 :
    Nat :=
  ec85815_2805_1_194 ec85815_2805_1_155

@[reducible] noncomputable def ec85815_2805_1_282 :
    Nat :=
  ec85815_2805_1_194 ec85815_2805_1_161

@[reducible] noncomputable def ec85815_2805_1_283 :
    Nat :=
  ec85815_2805_1_193 ec85815_2805_1_161

@[reducible] noncomputable def ec85815_2805_1_288 :
    Nat :=
  Nat.mul (nat_lit 10) ec85815_2805_1_283

@[reducible] noncomputable def ec85815_2805_1_291 :
    Nat :=
  ec85815_2805_1_194 ec85815_2805_1_167

@[reducible] noncomputable def ec85815_2805_1_293 :
    Nat :=
  Nat.mul (nat_lit 20) ec85815_2805_1_282

@[reducible] noncomputable def ec85815_2805_1_295 :
    Nat :=
  ec85815_2805_1_193 ec85815_2805_1_173

@[reducible] noncomputable def ec85815_2805_1_301 :
    Nat :=
  ec85815_2805_1_194 ec85815_2805_1_177

@[reducible] noncomputable def ec85815_2805_1_306 :
    Nat :=
  ec85815_2805_1_193 ec85815_2805_1_182

@[reducible] noncomputable def ec85815_2805_1_308 :
    Nat :=
  ec85815_2805_1_193 ec85815_2805_1_187

@[reducible] noncomputable def ec85815_2805_1_366 :
    Nat :=
  Nat.add ec85815_2805_1_214 ec85815_2805_1_252

@[reducible] noncomputable def ec85815_2805_1_372 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 592705486847999)) ec85815_2805_1_366

theorem ec85815_2805_1_373 :
    ∀ (f : Real), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (nat_lit 0) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec85815_2805_1_207 f)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 10) (ec85815_2805_1_124 f))) :=
  fun (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec85815_2805_1_207 f) (ec85815_2805_1_124 f) Bool.false (nat_lit 10) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec85815_2805_1_105 (ec85815_2805_1_124 f) Bool.false (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10)))

@[reducible] noncomputable def ec85815_2805_1_388 :
    Nat :=
  Nat.add ec85815_2805_1_295 ec85815_2805_1_197

@[reducible] noncomputable def ec85815_2805_1_400 :
    Nat :=
  Nat.add ec85815_2805_1_208 ec85815_2805_1_308

@[reducible] noncomputable def ec85815_2805_1_403 :
    Nat :=
  Nat.add ec85815_2805_1_259 ec85815_2805_1_260

@[reducible] noncomputable def ec85815_2805_1_404 :
    Nat :=
  ec85815_2805_1_22 ec85815_2805_1_400

@[reducible] noncomputable def ec85815_2805_1_405 :
    Nat :=
  Nat.add ec85815_2805_1_293 ec85815_2805_1_236

@[reducible] noncomputable def ec85815_2805_1_406 :
    Nat :=
  Nat.add ec85815_2805_1_273 ec85815_2805_1_258

@[reducible] noncomputable def ec85815_2805_1_409 :
    Nat :=
  ec85815_2805_1_6 ec85815_2805_1_406

@[reducible] noncomputable def ec85815_2805_1_413 :
    Nat :=
  Nat.add ec85815_2805_1_251 ec85815_2805_1_306

@[reducible] noncomputable def ec85815_2805_1_415 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 429496729599)) ec85815_2805_1_413

@[reducible] noncomputable def ec85815_2805_1_418 :
    Nat :=
  Nat.add ec85815_2805_1_291 ec85815_2805_1_288

@[reducible] noncomputable def ec85815_2805_1_420 :
    Nat :=
  Nat.add ec85815_2805_1_279 ec85815_2805_1_301

@[reducible] noncomputable def ec85815_2805_1_423 :
    Nat :=
  ec85815_2805_1_12 ec85815_2805_1_420

@[reducible] noncomputable def ec85815_2805_1_443 :
    Nat :=
  Nat.add ec85815_2805_1_241 ec85815_2805_1_388

@[reducible] noncomputable def ec85815_2805_1_447 :
    Nat :=
  Nat.add ec85815_2805_1_403 ec85815_2805_1_231

@[reducible] noncomputable def ec85815_2805_1_450 :
    Nat :=
  ec85815_2805_1_6 ec85815_2805_1_447

@[reducible] noncomputable def ec85815_2805_1_491 :
    Nat :=
  Nat.add ec85815_2805_1_372 ec85815_2805_1_409

@[reducible] noncomputable def ec85815_2805_1_501 :
    Nat :=
  Nat.add ec85815_2805_1_418 ec85815_2805_1_415

@[reducible] noncomputable def ec85815_2805_1_510 :
    Nat :=
  Nat.add ec85815_2805_1_443 ec85815_2805_1_423

@[reducible] noncomputable def ec85815_2805_1_526 :
    Nat :=
  Nat.add ec85815_2805_1_404 ec85815_2805_1_501

@[reducible] noncomputable def ec85815_2805_1_534 :
    Nat :=
  Nat.add ec85815_2805_1_405 ec85815_2805_1_510

theorem ec85815_2805_1_566 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20022506820730976) ec85815_2805_1_190 (ec85815_2805_1_563 P f) ec85815_2805_1_190 (ec85815_2805_1_563 P f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 20022506820730976) ec85815_2805_1_190 (ec85815_2805_1_563 P f)

theorem ec85815_2805_1_567 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20022506820730976) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20022506820730976) ec85815_2805_1_190 (ec85815_2805_1_563 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20022506820730976) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20022506820730976) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20022506820730976) ec85815_2805_1_190 (ec85815_2805_1_563 P f) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 20022506820730976) ec85815_2805_1_190 (ec85815_2805_1_563 P f)

theorem ec85815_2805_1_568 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20022506820730976) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20022506820730976) ec85815_2805_1_190 (ec85815_2805_1_563 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20022506820730976) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20022506820730976) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20022506820730976) ec85815_2805_1_190 (ec85815_2805_1_563 P f)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_2805_1_190 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 20022506820730976) ec85815_2805_1_190 (ec85815_2805_1_563 P f)

theorem ec85815_2805_1_569 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20022506820730976) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20022506820730976) ec85815_2805_1_190 (ec85815_2805_1_563 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20022506820730976) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20022506820730976) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20022506820730976) ec85815_2805_1_190 (ec85815_2805_1_563 P f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_2805_1_190 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 20022506820730976) ec85815_2805_1_190 (ec85815_2805_1_563 P f)

theorem ec85815_2805_1_571 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_2805_1_570 P f) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_2805_1_570 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec85815_2805_1_570 P f)

theorem ec85815_2805_1_572 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_2805_1_570 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_2805_1_570 P f) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_570 P f) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec85815_2805_1_570 P f)

theorem ec85815_2805_1_573 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_2805_1_570 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_2805_1_570 P f) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_570 P f) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec85815_2805_1_570 P f)

theorem ec85815_2805_1_575 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_2805_1_570 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_2805_1_570 P f) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_570 P f) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec85815_2805_1_570 P f)

theorem ec85815_2805_1_576 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_2805_1_570 P f) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_2805_1_570 P f) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_2805_1_570 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec85815_2805_1_570 P f)

theorem ec85815_2805_1_577 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_570 P f) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_570 P f) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_570 P f) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec85815_2805_1_570 P f)

theorem ec85815_2805_1_578 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_570 P f) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_570 P f) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec85815_2805_1_570 P f)

theorem ec85815_2805_1_579 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_2805_1_570 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_2805_1_570 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec85815_2805_1_570 P f)

theorem ec85815_2805_1_618 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20022506820730976) ec85815_2805_1_190 (ec85815_2805_1_563 P f) ec85815_2805_1_187 (ec85815_2805_1_558 P f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_567 P f ec85815_2805_1_187 (ec85815_2805_1_133 f) (ec85815_2805_1_558 P f) (ec85815_2805_1_566 P f)

theorem ec85815_2805_1_620 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20022506820730976) ec85815_2805_1_190 (ec85815_2805_1_563 P f) ec85815_2805_1_182 (ec85815_2805_1_555 P f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_567 P f ec85815_2805_1_182 (ec85815_2805_1_131 P) (ec85815_2805_1_555 P f) (ec85815_2805_1_618 P f)

theorem ec85815_2805_1_622 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20022506820730976) ec85815_2805_1_190 (ec85815_2805_1_563 P f) ec85815_2805_1_177 (ec85815_2805_1_550 P f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_567 P f ec85815_2805_1_177 (ec85815_2805_1_116 P) (ec85815_2805_1_550 P f) (ec85815_2805_1_620 P f)

theorem ec85815_2805_1_623 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20022506820730976) ec85815_2805_1_190 (ec85815_2805_1_563 P f) ec85815_2805_1_173 (ec85815_2805_1_546 P f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_567 P f ec85815_2805_1_173 (ec85815_2805_1_230 f) (ec85815_2805_1_546 P f) (ec85815_2805_1_622 P f)

theorem ec85815_2805_1_625 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20022506820730976) ec85815_2805_1_190 (ec85815_2805_1_563 P f) ec85815_2805_1_167 (ec85815_2805_1_541 P f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_567 P f ec85815_2805_1_167 (ec85815_2805_1_207 f) (ec85815_2805_1_541 P f) (ec85815_2805_1_623 P f)

theorem ec85815_2805_1_626 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_2805_1_570 P f) (ec85815_2805_1_137 f) ec85815_2805_1_288 → @Eq.{1} Real (ec85815_2805_1_207 f) (ec85815_2805_1_137 f) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_570 P f) (Nat.add ec85815_2805_1_291 ec85815_2805_1_288) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_575 P f (ec85815_2805_1_207 f) (ec85815_2805_1_137 f) ec85815_2805_1_291 ec85815_2805_1_288 (ec85815_2805_1_569 P f ec85815_2805_1_167 (ec85815_2805_1_207 f) (ec85815_2805_1_541 P f) (ec85815_2805_1_623 P f))

theorem ec85815_2805_1_627 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20022506820730976) ec85815_2805_1_190 (ec85815_2805_1_563 P f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_2805_1_124 f)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_2805_1_190 ec85815_2805_1_161) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_569 P f ec85815_2805_1_161 (ec85815_2805_1_124 f) (ec85815_2805_1_536 P f) (ec85815_2805_1_625 P f)

theorem ec85815_2805_1_628 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20022506820730976) ec85815_2805_1_190 (ec85815_2805_1_563 P f) ec85815_2805_1_161 (ec85815_2805_1_536 P f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_567 P f ec85815_2805_1_161 (ec85815_2805_1_124 f) (ec85815_2805_1_536 P f) (ec85815_2805_1_625 P f)

theorem ec85815_2805_1_629 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20022506820730976) ec85815_2805_1_190 (ec85815_2805_1_563 P f)) (ec85815_2805_1_124 f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_2805_1_190 ec85815_2805_1_161) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_568 P f ec85815_2805_1_161 (ec85815_2805_1_124 f) (ec85815_2805_1_536 P f) (ec85815_2805_1_625 P f)

theorem ec85815_2805_1_633 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_2805_1_570 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 20) (ec85815_2805_1_124 f))) (Nat.mul (nat_lit 20) ec85815_2805_1_282) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_579 P f (ec85815_2805_1_124 f) ec85815_2805_1_282 (nat_lit 20) (ec85815_2805_1_627 P f)

theorem ec85815_2805_1_634 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_2805_1_570 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec85815_2805_1_124 f)) (Nat.mul (nat_lit 10) ec85815_2805_1_283) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_571 P f (ec85815_2805_1_124 f) ec85815_2805_1_283 (nat_lit 10) (ec85815_2805_1_629 P f)

theorem ec85815_2805_1_637 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20022506820730976) ec85815_2805_1_190 (ec85815_2805_1_563 P f) ec85815_2805_1_155 (ec85815_2805_1_531 P f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_567 P f ec85815_2805_1_155 (ec85815_2805_1_139 P) (ec85815_2805_1_531 P f) (ec85815_2805_1_628 P f)

theorem ec85815_2805_1_638 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20022506820730976) ec85815_2805_1_190 (ec85815_2805_1_563 P f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_2805_1_139 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_2805_1_190 ec85815_2805_1_155) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_569 P f ec85815_2805_1_155 (ec85815_2805_1_139 P) (ec85815_2805_1_531 P f) (ec85815_2805_1_628 P f)

theorem ec85815_2805_1_639 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_2805_1_570 P f) (ec85815_2805_1_203 f) ec85815_2805_1_236 → @Eq.{1} Real (ec85815_2805_1_203 f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 20) (ec85815_2805_1_124 f)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_570 P f) (Nat.add ec85815_2805_1_293 ec85815_2805_1_236) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_572 P f (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 20) (ec85815_2805_1_124 f)) (ec85815_2805_1_203 f) ec85815_2805_1_293 ec85815_2805_1_236 (ec85815_2805_1_633 P f)

theorem ec85815_2805_1_640 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_2805_1_570 P f) (ec85815_2805_1_123 P) ec85815_2805_1_301 → @Eq.{1} Real (ec85815_2805_1_139 P) (ec85815_2805_1_123 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_570 P f) (Nat.add ec85815_2805_1_279 ec85815_2805_1_301) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_575 P f (ec85815_2805_1_139 P) (ec85815_2805_1_123 P) ec85815_2805_1_279 ec85815_2805_1_301 (ec85815_2805_1_638 P f)

theorem ec85815_2805_1_642 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20022506820730976) ec85815_2805_1_190 (ec85815_2805_1_563 P f) ec85815_2805_1_149 (ec85815_2805_1_522 P f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_567 P f ec85815_2805_1_149 (ec85815_2805_1_148 P) (ec85815_2805_1_522 P f) (ec85815_2805_1_637 P f)

theorem ec85815_2805_1_649 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20022506820730976) ec85815_2805_1_190 (ec85815_2805_1_563 P f) ec85815_2805_1_145 (ec85815_2805_1_519 P f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_567 P f ec85815_2805_1_145 ec85815_2805_1_26 (ec85815_2805_1_519 P f) (ec85815_2805_1_642 P f)

theorem ec85815_2805_1_655 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20022506820730976) ec85815_2805_1_190 (ec85815_2805_1_563 P f) ec85815_2805_1_134 (ec85815_2805_1_511 P f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_567 P f ec85815_2805_1_134 ec85815_2805_1_25 (ec85815_2805_1_511 P f) (ec85815_2805_1_649 P f)

theorem ec85815_2805_1_657 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20022506820730976) ec85815_2805_1_190 (ec85815_2805_1_563 P f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec85815_2805_1_25) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_2805_1_190 ec85815_2805_1_134) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_569 P f ec85815_2805_1_134 ec85815_2805_1_25 (ec85815_2805_1_511 P f) (ec85815_2805_1_649 P f)

theorem ec85815_2805_1_662 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20022506820730976) ec85815_2805_1_190 (ec85815_2805_1_563 P f) ec85815_2805_1_121 (ec85815_2805_1_504 P f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_567 P f ec85815_2805_1_121 ec85815_2805_1_28 (ec85815_2805_1_504 P f) (ec85815_2805_1_655 P f)

theorem ec85815_2805_1_663 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20022506820730976) ec85815_2805_1_190 (ec85815_2805_1_563 P f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec85815_2805_1_28) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_2805_1_190 ec85815_2805_1_121) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_569 P f ec85815_2805_1_121 ec85815_2805_1_28 (ec85815_2805_1_504 P f) (ec85815_2805_1_655 P f)

theorem ec85815_2805_1_669 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_2805_1_570 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec85815_2805_1_28)) (Nat.mul (nat_lit 6) ec85815_2805_1_250) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_579 P f ec85815_2805_1_28 ec85815_2805_1_250 (nat_lit 6) (ec85815_2805_1_663 P f)

theorem ec85815_2805_1_670 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20022506820730976) ec85815_2805_1_190 (ec85815_2805_1_563 P f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_2805_1_32 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_2805_1_190 ec85815_2805_1_112) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_569 P f ec85815_2805_1_112 (ec85815_2805_1_32 P) (ec85815_2805_1_500 P f) (ec85815_2805_1_662 P f)

theorem ec85815_2805_1_672 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20022506820730976) ec85815_2805_1_190 (ec85815_2805_1_563 P f) ec85815_2805_1_112 (ec85815_2805_1_500 P f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_567 P f ec85815_2805_1_112 (ec85815_2805_1_32 P) (ec85815_2805_1_500 P f) (ec85815_2805_1_662 P f)

theorem ec85815_2805_1_675 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @Eq.{1} Real (ec85815_2805_1_139 P) (ec85815_2805_1_123 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_570 P f) (Nat.add ec85815_2805_1_279 ec85815_2805_1_301) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_640 P f (ec85815_2805_1_569 P f ec85815_2805_1_177 (ec85815_2805_1_116 P) (ec85815_2805_1_550 P f) (ec85815_2805_1_620 P f))

theorem ec85815_2805_1_676 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_570 P f) (Nat.add ec85815_2805_1_279 ec85815_2805_1_301) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_675 P f (ec85815_2805_1_125 P)

theorem ec85815_2805_1_678 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_2805_1_570 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 230) (ec85815_2805_1_32 P))) (Nat.mul (nat_lit 230) ec85815_2805_1_246) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_579 P f (ec85815_2805_1_32 P) ec85815_2805_1_246 (nat_lit 230) (ec85815_2805_1_670 P f)

theorem ec85815_2805_1_680 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20022506820730976) ec85815_2805_1_190 (ec85815_2805_1_563 P f) ec85815_2805_1_100 (ec85815_2805_1_471 P f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_567 P f ec85815_2805_1_100 (ec85815_2805_1_253 f) (ec85815_2805_1_471 P f) (ec85815_2805_1_672 P f)

theorem ec85815_2805_1_681 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20022506820730976) ec85815_2805_1_190 (ec85815_2805_1_563 P f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_2805_1_253 f)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_2805_1_190 ec85815_2805_1_100) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_569 P f ec85815_2805_1_100 (ec85815_2805_1_253 f) (ec85815_2805_1_471 P f) (ec85815_2805_1_672 P f)

theorem ec85815_2805_1_683 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_570 P f) (Nat.mul (Nat.succ (nat_lit 6553599)) ec85815_2805_1_420) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_578 P f ec85815_2805_1_420 Bool.false (nat_lit 6553599) (ec85815_2805_1_676 P f)

theorem ec85815_2805_1_684 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_2805_1_570 P f) (ec85815_2805_1_131 P) ec85815_2805_1_306 → @Eq.{1} Real (ec85815_2805_1_131 P) (ec85815_2805_1_58 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_570 P f) (Nat.add ec85815_2805_1_251 ec85815_2805_1_306) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_572 P f (ec85815_2805_1_58 P) (ec85815_2805_1_131 P) ec85815_2805_1_251 ec85815_2805_1_306 (ec85815_2805_1_678 P f)

theorem ec85815_2805_1_688 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20022506820730976) ec85815_2805_1_190 (ec85815_2805_1_563 P f) ec85815_2805_1_98 (ec85815_2805_1_417 P f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_567 P f ec85815_2805_1_98 (ec85815_2805_1_203 f) (ec85815_2805_1_417 P f) (ec85815_2805_1_680 P f)

theorem ec85815_2805_1_689 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20022506820730976) ec85815_2805_1_190 (ec85815_2805_1_563 P f)) (ec85815_2805_1_203 f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_2805_1_190 ec85815_2805_1_98) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_568 P f ec85815_2805_1_98 (ec85815_2805_1_203 f) (ec85815_2805_1_417 P f) (ec85815_2805_1_680 P f)

theorem ec85815_2805_1_691 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_2805_1_570 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_2805_1_230 f) ec85815_2805_1_52) ec85815_2805_1_388 → @LT.lt.{0} Real Real.instLT (ec85815_2805_1_253 f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_2805_1_230 f) ec85815_2805_1_52) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_570 P f) (Nat.add ec85815_2805_1_241 ec85815_2805_1_388) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_573 P f (ec85815_2805_1_253 f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_2805_1_230 f) ec85815_2805_1_52) ec85815_2805_1_241 ec85815_2805_1_388 (ec85815_2805_1_681 P f)

theorem ec85815_2805_1_695 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20022506820730976) ec85815_2805_1_190 (ec85815_2805_1_563 P f) ec85815_2805_1_94 (ec85815_2805_1_401 P f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_567 P f ec85815_2805_1_94 ec85815_2805_1_27 (ec85815_2805_1_401 P f) (ec85815_2805_1_688 P f)

theorem ec85815_2805_1_697 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20022506820730976) ec85815_2805_1_190 (ec85815_2805_1_563 P f)) ec85815_2805_1_27 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_2805_1_190 ec85815_2805_1_94) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_568 P f ec85815_2805_1_94 ec85815_2805_1_27 (ec85815_2805_1_401 P f) (ec85815_2805_1_688 P f)

theorem ec85815_2805_1_699 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @Eq.{1} Real (ec85815_2805_1_207 f) (ec85815_2805_1_137 f) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_570 P f) (Nat.add ec85815_2805_1_291 ec85815_2805_1_288) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_626 P f (ec85815_2805_1_634 P f)

theorem ec85815_2805_1_700 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_570 P f) (Nat.add ec85815_2805_1_291 ec85815_2805_1_288) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_699 P f (ec85815_2805_1_373 f)

theorem ec85815_2805_1_702 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20022506820730976) ec85815_2805_1_190 (ec85815_2805_1_563 P f) ec85815_2805_1_85 (ec85815_2805_1_364 f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_567 P f ec85815_2805_1_85 (ec85815_2805_1_64 P) (ec85815_2805_1_364 f) (ec85815_2805_1_695 P f)

theorem ec85815_2805_1_706 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_570 P f) ec85815_2805_1_415 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_570 P f) (Nat.add ec85815_2805_1_418 ec85815_2805_1_415) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_577 P f ec85815_2805_1_418 ec85815_2805_1_415 Bool.false Bool.false (ec85815_2805_1_700 P f)

theorem ec85815_2805_1_712 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20022506820730976) ec85815_2805_1_190 (ec85815_2805_1_563 P f) ec85815_2805_1_77 (ec85815_2805_1_286 f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_567 P f ec85815_2805_1_77 ec85815_2805_1_151 (ec85815_2805_1_286 f) (ec85815_2805_1_702 P f)

theorem ec85815_2805_1_715 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20022506820730976) ec85815_2805_1_190 (ec85815_2805_1_563 P f) ec85815_2805_1_62 (ec85815_2805_1_247 f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_567 P f ec85815_2805_1_62 (ec85815_2805_1_2 f) (ec85815_2805_1_247 f) (ec85815_2805_1_712 P f)

theorem ec85815_2805_1_719 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @Eq.{1} Real (ec85815_2805_1_131 P) (ec85815_2805_1_58 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_570 P f) (Nat.add ec85815_2805_1_251 ec85815_2805_1_306) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_684 P f (ec85815_2805_1_568 P f ec85815_2805_1_182 (ec85815_2805_1_131 P) (ec85815_2805_1_555 P f) (ec85815_2805_1_618 P f))

theorem ec85815_2805_1_720 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_570 P f) (Nat.add ec85815_2805_1_251 ec85815_2805_1_306) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_719 P f (ec85815_2805_1_97 P)

theorem ec85815_2805_1_724 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20022506820730976) ec85815_2805_1_190 (ec85815_2805_1_563 P f) ec85815_2805_1_30 (ec85815_2805_1_176 f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_567 P f ec85815_2805_1_30 ec85815_2805_1_122 (ec85815_2805_1_176 f) (ec85815_2805_1_715 P f)

theorem ec85815_2805_1_728 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_570 P f) (Nat.mul (Nat.succ (nat_lit 429496729599)) ec85815_2805_1_413) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_578 P f ec85815_2805_1_413 Bool.false (nat_lit 429496729599) (ec85815_2805_1_720 P f)

theorem ec85815_2805_1_735 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20022506820730976) ec85815_2805_1_190 (ec85815_2805_1_563 P f)) (ec85815_2805_1_117 f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_2805_1_190 ec85815_2805_1_3) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_568 P f ec85815_2805_1_3 (ec85815_2805_1_117 f) ec85815_2805_1_87 (ec85815_2805_1_724 P f)

theorem ec85815_2805_1_736 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20022506820730976) ec85815_2805_1_190 (ec85815_2805_1_563 P f) ec85815_2805_1_3 ec85815_2805_1_87 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_567 P f ec85815_2805_1_3 (ec85815_2805_1_117 f) ec85815_2805_1_87 (ec85815_2805_1_724 P f)

theorem ec85815_2805_1_742 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20022506820730976) ec85815_2805_1_190 (ec85815_2805_1_563 P f)) ec85815_2805_1_52 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_2805_1_190 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_568 P f (nat_lit 1) ec85815_2805_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20022506820730976)) (ec85815_2805_1_736 P f)

theorem ec85815_2805_1_743 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_2805_1_570 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_2805_1_117 f))) ec85815_2805_1_208 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec85815_2805_1_570 P f) (ec85815_2805_1_117 f) ec85815_2805_1_208 (ec85815_2805_1_735 P f)

theorem ec85815_2805_1_750 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_2805_1_570 P f) (ec85815_2805_1_133 f) ec85815_2805_1_308 → @Eq.{1} Real (ec85815_2805_1_133 f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_2805_1_117 f)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_570 P f) (Nat.add ec85815_2805_1_208 ec85815_2805_1_308) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_572 P f (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_2805_1_117 f)) (ec85815_2805_1_133 f) ec85815_2805_1_208 ec85815_2805_1_308 (ec85815_2805_1_743 P f)

theorem ec85815_2805_1_759 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @Eq.{1} Real (ec85815_2805_1_133 f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_2805_1_117 f)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_570 P f) (Nat.add ec85815_2805_1_208 ec85815_2805_1_308) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_750 P f (ec85815_2805_1_568 P f ec85815_2805_1_187 (ec85815_2805_1_133 f) (ec85815_2805_1_558 P f) (ec85815_2805_1_566 P f))

theorem ec85815_2805_1_760 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_570 P f) (Nat.add ec85815_2805_1_208 ec85815_2805_1_308) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_759 P f (ec85815_2805_1_119 f).1

theorem ec85815_2805_1_764 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_570 P f) (Nat.mul (Nat.succ (nat_lit 655359)) ec85815_2805_1_400) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_578 P f ec85815_2805_1_400 Bool.false (nat_lit 655359) (ec85815_2805_1_760 P f)

theorem ec85815_2805_1_767 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @Eq.{1} Real (ec85815_2805_1_203 f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 20) (ec85815_2805_1_124 f)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_570 P f) (Nat.add ec85815_2805_1_293 ec85815_2805_1_236) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_639 P f (ec85815_2805_1_689 P f)

theorem ec85815_2805_1_768 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_570 P f) (Nat.add ec85815_2805_1_293 ec85815_2805_1_236) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_767 P f (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec85815_2805_1_203 f) (ec85815_2805_1_124 f) Bool.false (nat_lit 20) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec85815_2805_1_110 (ec85815_2805_1_124 f) Bool.false (nat_lit 20) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 20))))

theorem ec85815_2805_1_771 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_570 P f) ec85815_2805_1_501 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_570 P f) (Nat.add ec85815_2805_1_404 ec85815_2805_1_501) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_577 P f ec85815_2805_1_404 ec85815_2805_1_501 Bool.false Bool.false (ec85815_2805_1_764 P f)

theorem ec85815_2805_1_775 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_570 P f) ec85815_2805_1_510 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_570 P f) (Nat.add ec85815_2805_1_405 ec85815_2805_1_510) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_577 P f ec85815_2805_1_405 ec85815_2805_1_510 Bool.false Bool.true (ec85815_2805_1_768 P f)

theorem ec85815_2805_1_780 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_2805_1_570 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_2805_1_230 f) ec85815_2805_1_52) (Nat.add ec85815_2805_1_295 ec85815_2805_1_197) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_576 P f (ec85815_2805_1_230 f) ec85815_2805_1_52 ec85815_2805_1_295 ec85815_2805_1_197 (ec85815_2805_1_568 P f ec85815_2805_1_173 (ec85815_2805_1_230 f) (ec85815_2805_1_546 P f) (ec85815_2805_1_622 P f)) (ec85815_2805_1_742 P f)

theorem ec85815_2805_1_845 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_570 P f) (Nat.add ec85815_2805_1_418 ec85815_2805_1_415) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_706 P f (ec85815_2805_1_728 P f)

theorem ec85815_2805_1_872 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @LT.lt.{0} Real Real.instLT (ec85815_2805_1_253 f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_2805_1_230 f) ec85815_2805_1_52) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_570 P f) (Nat.add ec85815_2805_1_241 ec85815_2805_1_388) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_691 P f (ec85815_2805_1_780 P f)

theorem ec85815_2805_1_873 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_570 P f) (Nat.add ec85815_2805_1_241 ec85815_2805_1_388) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_872 P f (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_ceil (ec85815_2805_1_199 f)).2.1

theorem ec85815_2805_1_881 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_570 P f) ec85815_2805_1_423 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_570 P f) (Nat.add ec85815_2805_1_443 ec85815_2805_1_423) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_577 P f ec85815_2805_1_443 ec85815_2805_1_423 Bool.true Bool.false (ec85815_2805_1_873 P f)

theorem ec85815_2805_1_944 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_570 P f) (Nat.add ec85815_2805_1_443 ec85815_2805_1_423) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_881 P f (ec85815_2805_1_683 P f)

theorem ec85815_2805_1_952 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_570 P f) (Nat.add ec85815_2805_1_404 ec85815_2805_1_501) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_771 P f (ec85815_2805_1_845 P f)

theorem ec85815_2805_1_1000 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_570 P f) (Nat.add ec85815_2805_1_405 ec85815_2805_1_510) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_775 P f (ec85815_2805_1_944 P f)

theorem ec85815_2805_1_1003 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_570 P f) ec85815_2805_1_526 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_570 P f) (Nat.add ec85815_2805_1_534 ec85815_2805_1_526) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_577 P f ec85815_2805_1_534 ec85815_2805_1_526 Bool.true Bool.false (ec85815_2805_1_1000 P f)

theorem ec85815_2805_1_1052 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_570 P f) (Nat.add ec85815_2805_1_534 ec85815_2805_1_526) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_1003 P f (ec85815_2805_1_952 P f)

variable (hf : InterpolationScale P f) (hc : Count C f m ν)
include hf hc

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_1 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1337128461708882217980) (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_4 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_19 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_20 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48883067041668) (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_22 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_26 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22915844) (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_41 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec85815_3236_1_22

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_43 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec85815_3236_1_19

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_44 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48883067041668) ec85815_3236_1_20

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_45 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22915844) ec85815_3236_1_26

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_47 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1337128461708882217980) ec85815_3236_1_1

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_51 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) ec85815_3236_1_4

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_148 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_3236_1_79 (ec85815_3236_1_73 P C)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_156 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_3236_1_143 (ec85815_3236_1_9 P)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_164 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_3236_1_143 (ec85815_3236_1_58 P)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_173 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_3236_1_143 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) ec85815_3236_1_46

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_175 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_178 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc ec85815_3236_1_52)))

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_180 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_3236_1_148 P C ec85815_3236_1_62

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_188 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_3236_1_156 P ec85815_3236_1_48

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_189 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_3236_1_156 P ec85815_3236_1_55

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_192 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_3236_1_156 P ec85815_3236_1_60

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_194 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ Real.exp (ec85815_3236_1_173 P)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_199 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec85815_3236_1_178

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_202 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_3236_1_173 P)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_203 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_3236_1_192 P)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_204 :
    Real :=
  ec85815_3236_1_0 ec85815_3236_1_178

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_205 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_3236_1_188 P)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_206 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_3236_1_194 P)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_208 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_3236_1_164 P ec85815_3236_1_46

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_209 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_3236_1_189 P)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_211 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_3236_1_164 P ec85815_3236_1_50

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_217 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_3236_1_14 (ec85815_3236_1_189 P)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_219 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_3236_1_203 P)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_223 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_3236_1_0 (ec85815_3236_1_192 P)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_224 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_3236_1_211 P)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_225 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ Real.exp (ec85815_3236_1_217 P)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_226 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec85815_3236_1_211 P)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_227 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_3236_1_208 P)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_231 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_3236_1_223 P)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_236 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_3236_1_225 P)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_243 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_3236_1_79 ec85815_3236_1_174 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_244 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ Real.exp (ec85815_3236_1_243 P)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_245 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_3236_1_224 P) ec85815_3236_1_36

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_246 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_3236_1_187 f) (ec85815_3236_1_101 P C)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_253 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_230 f (ec85815_3236_1_73 P C)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_255 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_3236_1_244 P)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_261 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_3236_1_120 (ec85815_3236_1_59 P) ec85815_3236_1_171

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_262 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_3236_1_253 P C f)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_263 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ Real.exp (ec85815_3236_1_261 P)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_264 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_3236_1_79 (ec85815_3236_1_59 P) ec85815_3236_1_207

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_267 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_3236_1_120 ec85815_3236_1_62 (ec85815_3236_1_192 P)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_270 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_3236_1_148 P C (ec85815_3236_1_208 P)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_272 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_3236_1_263 P)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_311 :
    Real → Real :=
  fun (f : Real) ↦ ec85815_3236_1_79 ec85815_3236_1_175 (ec85815_3236_1_200 f)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_321 :
    Real → Real :=
  fun (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_3236_1_311 f)

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_105 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 20) (@instOfNatAtLeastTwo.{0} Real (nat_lit 20) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 19) (instOfNatNat (nat_lit 19))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 18) (instOfNatNat (nat_lit 18))))))

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_111 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_163 :
    Real → Real :=
  fun (f : Real) ↦ ec85815_4058_1_67 ec85815_4058_1_105 (ec85815_4058_1_117 f)

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_165 :
    Real → Real :=
  fun (f : Real) ↦ ec85815_4058_1_67 ec85815_4058_1_111 (ec85815_4058_1_117 f)

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_175 :
    Real → Real :=
  fun (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_4058_1_163 f)

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_84 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 20) (@instOfNatAtLeastTwo.{0} Real (nat_lit 20) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 19) (instOfNatNat (nat_lit 19))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 18) (instOfNatNat (nat_lit 18))))))

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_102 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_143 :
    Real → Real :=
  fun (f : Real) ↦ ec85815_4185_1_47 ec85815_4185_1_84 (ec85815_4185_1_101 f)

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_150 :
    Real → Real :=
  fun (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_4185_1_143 f)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_424 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_432 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 20) (@instOfNatAtLeastTwo.{0} Real (nat_lit 20) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 19) (instOfNatNat (nat_lit 19))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 18) (instOfNatNat (nat_lit 18))))))

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_514 :
    Real → Real :=
  ec85815_4452_1_150 ec85815_4452_1_424

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_567 :
    Nat → Real :=
  fun (m : Nat) ↦ ec85815_4452_1_514 (ec85815_4452_1_57 m)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_593 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_4452_1_567 m)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_699 :
    Nat → Nat → Real :=
  fun (m ν : Nat) ↦ ec85815_4452_1_150 (ec85815_4452_1_567 m) (ec85815_4452_1_53 ν)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_709 :
    Nat → Nat → Real :=
  fun (m ν : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_4452_1_699 m ν)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_759 :
    Real → Real :=
  fun (f : Real) ↦ ec85815_4452_1_514 (ec85815_4452_1_454 f)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_762 :
    Real → Real :=
  fun (f : Real) ↦ ec85815_4452_1_150 ec85815_4452_1_432 (ec85815_4452_1_454 f)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_781 :
    Real → Real :=
  fun (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_4452_1_762 f)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1015 :
    Nat → Nat → Int → Real :=
  fun (m ν : Nat) (t : Int) ↦ ec85815_4452_1_150 (ec85815_4452_1_699 m ν) (ec85815_4452_1_744 m t)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1028 :
    Nat → Nat → Int → Real :=
  fun (m ν : Nat) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_4452_1_1015 m ν t)

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_149 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc ec85815_4825_1_39))))

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_78 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_82 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_90 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec85815_5068_1_78

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_94 :
    Real :=
  ec85815_5068_1_1 ec85815_5068_1_78

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_132 :
    Real → Real :=
  fun (f : Real) ↦ ec85815_5068_1_39 (ec85815_5068_1_75 f) ec85815_5068_1_94

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_144 :
    Real → Real :=
  fun (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_5068_1_132 f)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_519 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc ec85815_5526_1_112))))

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_IdentityCongruences
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instIsOrderedAddMonoid _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderZ _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFiniteSubtypePlaceEqOptionPrimesBase _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom.instFiniteConfig _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.instFiniteConfig _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Transports reducing to the identity

The transport calculus of `ABC.Effective.Fold.IdTrip` applies with
modulus `C.modulus a` and height allowance `e * C.rate a` at label `a`.
Conjugating a matrix by a matching permutation preserves its reduction
to the identity.
-/

section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport

open OAI.NumberTheory.ABC Decoder Transport

variable {P : ProbeParameters} {ι κ : Type} [Fintype ι] [Fintype κ]

namespace IdentityTransport

variable {C : Setup P} {a : Label P} {x y z : ι → Mask P} {e e' : ℝ}

theorem mono (t : IdentityTransport C a x y e) (he : e ≤ e') :
    IdentityTransport C a x y e' :=
  ABC.Effective.Fold.IdTrip.mono t (mul_le_mul_of_nonneg_right he (C.rate_pos a).le) he

theorem of_close (C : Setup P) (a : Label P)
    (close : (Nat.card {i // x i ≠ y i} : ℝ) ≤ e * Fintype.card ι) :
    IdentityTransport C a x y e := by
  classical
  exact mk (transport_one close) (red_one _)

theorem refl (C : Setup P) (a : Label P) (x : ι → Mask P) :
    IdentityTransport C a x x 0 :=
  of_close C a (by simp)

/-- Change matched inputs for a repair to target masks determined by the
input mask. Output mismatch costs no more than input mismatch. -/
theorem rematch (f : Mask P → Mask P) (m : Match x y e')
    (t : IdentityTransport C a y (f ∘ y) e) :
    IdentityTransport C a x (f ∘ x) (e + 2 * e') := by
  obtain ⟨π, hπ⟩ := m
  have back : IdentityTransport C a ((f ∘ y) ∘ π) (f ∘ x) e' := by
    apply of_close
    refine le_trans (Nat.cast_le.mpr ?_) hπ
    exact Nat.card_le_card_of_injective _
      (Subtype.impEmbedding _ _ (fun _ he he' => he (congrArg f he'.symm))).injective
  have there : IdentityTransport C a x (y ∘ π) e' := of_close C a hπ
  rw [two_mul, ← add_assoc, add_comm e e']
  exact (there.trans (t.reindex π)).trans back

end IdentityTransport
end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_SmallMasks
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Small representatives of integral masks

At a helper the least residues modulo `ℓ^s` and the entries of
masks in the initial box are bounded by `exp (span P 385)`.
-/

section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport

open ABC.Effective.Fold (Tiny reduce)
open OAI.NumberTheory.ABC Decoder Transport
open Real (exp log)

variable (P : ProbeParameters)

@[reducible] noncomputable def ec98142_1129_1_228 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98142_1129_1_224

@[reducible] noncomputable def ec98142_1129_1_229 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98142_1129_1_224

@[reducible] noncomputable def ec98142_1129_1_232 :
    Nat :=
  ec98142_1129_1_228 (nat_lit 1)

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_Padding
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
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

theorem ec69537_1574_1_19 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) {a₁ a₂ : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P} (f : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P → Prop), @Eq.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) a₁ a₂ → @Eq.{1} Prop (f a₁) (f a₂) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @congrArg.{1, 1} (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) Prop

@[reducible] noncomputable def ec69537_1574_1_96 :
    Nat :=
  ec69537_1574_1_92 (nat_lit 1)

@[reducible] noncomputable def ec69537_1574_1_98 :
    Nat :=
  Nat.mul (nat_lit 69) ec69537_1574_1_96

@[reducible] noncomputable def ec69537_1574_1_105 :
    Nat :=
  ec69537_1574_1_91 ec69537_1574_1_20

@[reducible] noncomputable def ec69537_1574_1_111 :
    Nat :=
  Nat.mul (nat_lit 100) ec69537_1574_1_105

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_PaddedPath
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0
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
@[reducible] noncomputable def ec27420_2864_1_1 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29514790517935282666600) (nat_lit 1)

omit hy in
@[reducible] noncomputable def ec27420_2864_1_3 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)

omit hy in
@[reducible] noncomputable def ec27420_2864_1_7 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10725960) (nat_lit 1)

omit hy in
@[reducible] noncomputable def ec27420_2864_1_8 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) (nat_lit 1)

omit hy in
@[reducible] noncomputable def ec27420_2864_1_10 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18446744073709551695800) (nat_lit 1)

omit hy in
@[reducible] noncomputable def ec27420_2864_1_13 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) (nat_lit 1)

omit hy in
@[reducible] noncomputable def ec27420_2864_1_18 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) (nat_lit 1)

omit hy in
@[reducible] noncomputable def ec27420_2864_1_19 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13944233973689191777979191001088) (nat_lit 1)

omit hy in
@[reducible] noncomputable def ec27420_2864_1_21 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) (nat_lit 1)

omit hy in
@[reducible] noncomputable def ec27420_2864_1_25 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)

omit hy in
@[reducible] noncomputable def ec27420_2864_1_27 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4531024) (nat_lit 1)

omit hy in
@[reducible] noncomputable def ec27420_2864_1_28 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 128) (nat_lit 1)

omit hy in
@[reducible] noncomputable def ec27420_2864_1_40 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec27420_2864_1_8

omit hy in
@[reducible] noncomputable def ec27420_2864_1_41 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) ec27420_2864_1_3

omit hy in
@[reducible] noncomputable def ec27420_2864_1_42 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10725960) ec27420_2864_1_7

omit hy in
@[reducible] noncomputable def ec27420_2864_1_43 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 128) ec27420_2864_1_28

omit hy in
@[reducible] noncomputable def ec27420_2864_1_44 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18446744073709551695800) ec27420_2864_1_10

omit hy in
@[reducible] noncomputable def ec27420_2864_1_45 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29514790517935282666600) ec27420_2864_1_1

omit hy in
@[reducible] noncomputable def ec27420_2864_1_46 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13944233973689191777979191001088) ec27420_2864_1_19

omit hy in
@[reducible] noncomputable def ec27420_2864_1_47 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec27420_2864_1_18

omit hy in
@[reducible] noncomputable def ec27420_2864_1_51 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) ec27420_2864_1_13

omit hy in
@[reducible] noncomputable def ec27420_2864_1_53 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) ec27420_2864_1_21

omit hy in
@[reducible] noncomputable def ec27420_2864_1_55 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4531024) ec27420_2864_1_27

omit hy in
@[reducible] noncomputable def ec27420_2864_1_56 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec27420_2864_1_25

omit hy in
@[reducible] noncomputable def ec27420_2864_1_60 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_17 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)

omit hy in
@[reducible] noncomputable def ec27420_2864_1_64 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → {β : Type} → {γ : outParam.{2} Type} → HMul.{0, 0, 0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) β γ → @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing → β → γ :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @HMul.hMul.{0, 0, 0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing)

omit hy in
@[reducible] noncomputable def ec27420_2864_1_75 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec27420_2864_1_59 P)

omit hy in
@[reducible] noncomputable def ec27420_2864_1_80 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec27420_2864_1_59 P)

omit hy in
@[reducible] noncomputable def ec27420_2864_1_85 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → Int → @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.ABC.Decoder.central.{0} Int Int.instCommRing (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.s_ne_zero P)

omit hy in
@[reducible] noncomputable def ec27420_2864_1_93 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27420_2864_1_60 P)

omit hy in
@[reducible] noncomputable def ec27420_2864_1_137 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec27420_2864_1_93 P)

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end


