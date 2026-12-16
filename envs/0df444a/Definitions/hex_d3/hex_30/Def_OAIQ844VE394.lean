-- Prove2me | Definitions.hex_d3.hex_30.Def_OAIQ844VE394
-- name    : OAIQ844VE394
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T22:04:42.155546+00:00
-- url     : https://prove2.me/theorems/d3304a95-1d8d-58a4-b2a7-85aced0192d9
-- title:
--   Definitions bundle OAIQ844VE394 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 339 declarations of OpenAI's Lean: 329 definitions and 10 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_6895_1_425`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_6895_1_477`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_6895_1_478`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_6895_1_479`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_6895_1_480`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_6895_1_481`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_6895_1_482`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_6895_1_483`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_6895_1_485`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_6895_1_487`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_6895_1_488`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_6895_1_489`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_6895_1_490`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_6895_1_491`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_6895_1_493`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_6895_1_494`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_6895_1_495`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_6895_1_497`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_6895_1_498`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_6895_1_499`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_6895_1_500`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_6895_1_501`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_6895_1_502`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_6895_1_504`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_6895_1_505`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_6895_1_506`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_6895_1_507`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_6895_1_508`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_6895_1_509`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_6895_1_510`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_6895_1_511`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_6895_1_513`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_6895_1_514`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_6895_1_515`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_6895_1_516`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_6895_1_517`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_6895_1_529`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_6895_1_530`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_6895_1_531`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_6895_1_532` and 289 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_GluingCorrection`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/GluingCorrection.lean), [`EffectiveVojta_Jacobian_ShortRows`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ShortRows.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE384` and `OAIQ844VE385` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE401` and `OAIQ844VE403`.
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
import Definitions.hex_fa.hex_2c.Def_OAIQ844VE384
import Definitions.hex_41.hex_c4.Def_OAIQ844VE385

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

/-! ## Single correction -/

/-! ## Correcting -/

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_425 :
    (p : Nat) → Fact (Nat.Prime p) → CommSemiring.{0} (ZMod p) :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_330 p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_477 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_389 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_478 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → Fact (Nat.Prime p) → (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int) → Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → OAI.NumberTheory.ABC.Witt.W.{0} p (ec73929_6895_1_39 B K H a) (ZMod p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_407 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_479 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_397 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_480 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @AlgHom.{0, 0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a) (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a) (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0))) (@AddMonoidAlgebra.semiring.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@Finsupp.instAddMonoid.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) Nat Nat.instAddMonoid)) (@AddMonoidAlgebra.semiring.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@Finsupp.instAddMonoid.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) Nat Nat.instAddMonoid)) (@AddMonoidAlgebra.algebra.{0, 0, 0} (ZMod p) (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0))) (@CommSemiring.toSemiring.{0} (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@Algebra.id.{0} (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@Finsupp.instAddMonoid.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) Nat Nat.instAddMonoid)) (@AddMonoidAlgebra.algebra.{0, 0, 0} (ZMod p) (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0))) (@CommSemiring.toSemiring.{0} (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@Algebra.id.{0} (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@Finsupp.instAddMonoid.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) Nat Nat.instAddMonoid)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_396 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_481 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → Add.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_375 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_482 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → Fact (Nat.Prime p) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) → ZMod p :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_388 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_483 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → {p_1 : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → Prop} → (@Exists.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) fun (x : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) ↦ p_1 x) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ @ec73929_6895_1_366 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_485 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_390 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_487 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_391 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_488 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → Mul.{0} (@AddMonoidAlgebra.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) Nat ec73929_6895_1_18) (ec73929_6895_1_71 p ec_h0)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_383 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_489 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_367 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_490 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_370 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_491 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → NonUnitalNonAssocSemiring.{0} (@AddMonoidAlgebra.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_39 B K H a))) Nat ec73929_6895_1_18) (ec73929_6895_1_71 p ec_h0)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_371 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_493 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_369 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_494 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_380 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_495 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → Fact (Nat.Prime p) → Int → OAI.NumberTheory.ABC.Witt.W.{0} p (ec73929_6895_1_39 B K H a) (ZMod p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_381 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_497 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → Fact (Nat.Prime p) → (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) → @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → OAI.NumberTheory.ABC.Witt.W.{0} p (ec73929_6895_1_39 B K H a) (ZMod p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_373 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_498 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_382 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_499 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → Nat → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_401 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_500 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → NonUnitalNonAssocSemiring.{0} (@AddMonoidAlgebra.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) Nat ec73929_6895_1_18) (ec73929_6895_1_71 p ec_h0)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_384 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_501 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → NonUnitalNonAssocSemiring.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_398 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_502 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → Fact (Nat.Prime p) → (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) → ZMod p :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (x₀ : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) ↦ ec73929_6895_1_409 B K H a p ec_h0 x₀

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_504 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0) → ZMod p :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (V : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0)) ↦ ec73929_6895_1_482 B K H a p ec_h0 V

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_505 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (V : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0)) ↦ ec73929_6895_1_485 B K H a p ec_h0 V

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_506 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → Fact (Nat.Prime p) → (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) → ZMod p :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (x₀ : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) ↦ ec73929_6895_1_411 B K H a p ec_h0 x₀

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_507 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → Fact (Nat.Prime p) → (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) → @AlgHom.{0, 0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p)) (@AddMonoidAlgebra.semiring.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@Finsupp.instAddMonoid.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) Nat Nat.instAddMonoid)) (@CommSemiring.toSemiring.{0} (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@AddMonoidAlgebra.algebra.{0, 0, 0} (ZMod p) (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p)) (@CommSemiring.toSemiring.{0} (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@Algebra.id.{0} (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@Finsupp.instAddMonoid.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) Nat Nat.instAddMonoid)) (ec73929_6895_1_54 p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (x₀ : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) ↦ ec73929_6895_1_408 B K H a p ec_h0 x₀

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_508 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → (I : Type) → Fintype.{0} I → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_247 B K H a) (ZMod p) (ec73929_6895_1_235 p ec_h0)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_247 B K H a) (ZMod p) (ec73929_6895_1_235 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (I : Type) (fin : Fintype.{0} I) ↦ ec73929_6895_1_416 B K H a p ec_h0 I fin

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_509 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → (I : Type) → Fintype.{0} I → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_247 B K H a) (ZMod p) (ec73929_6895_1_235 p ec_h0)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_247 B K H a) (ZMod p) (ec73929_6895_1_235 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (I : Type) (fin : Fintype.{0} I) ↦ ec73929_6895_1_417 B K H a p ec_h0 I fin

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_510 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → (I : Type) → Fintype.{0} I → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_247 B K H a) (ZMod p) (ec73929_6895_1_235 p ec_h0)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_247 B K H a) (ZMod p) (ec73929_6895_1_235 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (I : Type) (fin : Fintype.{0} I) ↦ ec73929_6895_1_414 B K H a p ec_h0 I fin

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_511 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → Fact (Nat.Prime p) → (I : Type) → Fintype.{0} I → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_247 B K H a) (ZMod p) (ec73929_6895_1_35 p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_247 B K H a) (ZMod p) (ec73929_6895_1_35 p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (I : Type) (fin : Fintype.{0} I) ↦ ec73929_6895_1_415 B K H a p ec_h0 I fin

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_513 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0) → ZMod p → ZMod p :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (V : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0)) ↦ ec73929_6895_1_423 p ec_h0 (ec73929_6895_1_504 B K H a p ec_h0 V)

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_514 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (V : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0)) ↦ ec73929_6895_1_498 B K H a p ec_h0 (ec73929_6895_1_505 B K H a p ec_h0 V)

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_515 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0) → ZMod p :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (x₀ : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) (V : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0)) ↦ ec73929_6895_1_502 B K H a p ec_h0 x₀ (ec73929_6895_1_505 B K H a p ec_h0 V)

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_516 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0) → ZMod p → ZMod p :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (x₀ : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) (V : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0)) ↦ ec73929_6895_1_423 p ec_h0 (ec73929_6895_1_515 B K H a p ec_h0 x₀ V)

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_517 :
    (p : Nat) → Fact (Nat.Prime p) → CommSemiring.{0} (ZMod p) :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_425 p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_529 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Nat :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_6895_1_437 B K H a

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_530 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_6895_1_431 B K H a

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_531 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_6895_1_432 B K H a

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_532 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → @MvPolynomial.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) Int Int.instCommSemiring :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_6895_1_439 B K H a

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_533 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → {σ : Type} → Nat → Prod.{0, 0} σ (Fin (ec73929_6895_1_39 B K H a)) → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ @ec73929_6895_1_436 B K H a

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_534 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_6895_1_435 B K H a

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_537 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) → Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_6895_1_433 B K H a

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_538 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_6895_1_434 B K H a

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_540 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ ec73929_6895_1_449 B K H a p

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_541 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Nat → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ ec73929_6895_1_456 B K H a p

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_542 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Nat → Nat :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ ec73929_6895_1_442 B K H a p

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_543 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Nat → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ ec73929_6895_1_450 B K H a p

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_544 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Nat → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ ec73929_6895_1_441 B K H a p

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_546 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Nat → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ ec73929_6895_1_444 B K H a p

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_547 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → Add.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ ec73929_6895_1_451 B K H a p

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_548 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → Mul.{0} (@AddMonoidAlgebra.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_39 B K H a))) Nat ec73929_6895_1_18) (ec73929_6895_1_55 p)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ ec73929_6895_1_452 B K H a p

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_551 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Nat → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ ec73929_6895_1_448 B K H a p

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_552 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ ec73929_6895_1_447 B K H a p

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_554 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Nat → Nat :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ ec73929_6895_1_443 B K H a p

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_555 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → FunLike.{1, 1, 1} (@AlgHom.{0, 0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p)) (ZMod p) (ec73929_6895_1_35 p) (ec73929_6895_1_143 B K H a p) (ec73929_6895_1_55 p) (ec73929_6895_1_166 B K H a p) (ec73929_6895_1_54 p)) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p)) (ZMod p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ ec73929_6895_1_455 B K H a p

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_557 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → Fact (Nat.Prime p) → (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) → @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → OAI.NumberTheory.ABC.Witt.W.{0} p (ec73929_6895_1_39 B K H a) (ZMod p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_497 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_558 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_490 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_559 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_471 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_560 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → Fact (Nat.Prime p) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_468 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_561 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_489 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_562 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → Fact (Nat.Prime p) → Int → OAI.NumberTheory.ABC.Witt.W.{0} p (ec73929_6895_1_39 B K H a) (ZMod p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_495 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_563 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → {p_1 : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → Prop} → (@Exists.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) fun (x : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) ↦ p_1 x) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ @ec73929_6895_1_483 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_564 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_494 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_566 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @DistribMulAction.{0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@Semiring.toMonoid.{0} (ZMod p) (ec73929_6895_1_71 p ec_h0)) (@AddCommMonoid.toAddMonoid.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@Semiring.toAddCommMonoid.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (ec73929_6895_1_155 B K H a p ec_h0))) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_460 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_568 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → NonUnitalNonAssocSemiring.{0} (@AddMonoidAlgebra.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) Nat ec73929_6895_1_18) (ec73929_6895_1_71 p ec_h0)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_500 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_569 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → NonUnitalNonAssocSemiring.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_465 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_570 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → Mul.{0} (@AddMonoidAlgebra.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) Nat ec73929_6895_1_18) (ec73929_6895_1_71 p ec_h0)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_488 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_571 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → AddCommMonoid.{0} (@AddMonoidAlgebra.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) Nat ec73929_6895_1_18) (ec73929_6895_1_71 p ec_h0)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_476 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_572 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @Module.{0, 0} (ZMod p) (@AddMonoidAlgebra.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_39 B K H a))) Nat ec73929_6895_1_18) (ec73929_6895_1_71 p ec_h0)) (ec73929_6895_1_71 p ec_h0) (@AddMonoidAlgebra.instAddCommMonoid.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_39 B K H a))) Nat ec73929_6895_1_18) (ec73929_6895_1_71 p ec_h0)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_464 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_573 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @DistribMulAction.{0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@Semiring.toMonoid.{0} (ZMod p) (ec73929_6895_1_71 p ec_h0)) (@AddCommMonoid.toAddMonoid.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@Semiring.toAddCommMonoid.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (ec73929_6895_1_151 B K H a p ec_h0))) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_473 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_574 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_493 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_575 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → NonUnitalNonAssocSemiring.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_501 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_576 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → Nat → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_499 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_577 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → Fact (Nat.Prime p) → (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int) → Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → OAI.NumberTheory.ABC.Witt.W.{0} p (ec73929_6895_1_39 B K H a) (ZMod p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_478 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_578 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_487 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_579 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @Module.{0, 0} (ZMod p) (@AddMonoidAlgebra.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) Nat ec73929_6895_1_18) (ec73929_6895_1_71 p ec_h0)) (ec73929_6895_1_71 p ec_h0) (@AddMonoidAlgebra.instAddCommMonoid.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) Nat ec73929_6895_1_18) (ec73929_6895_1_71 p ec_h0)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_474 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_580 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_470 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_581 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @AlgHom.{0, 0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a) (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a) (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0))) (@AddMonoidAlgebra.semiring.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@Finsupp.instAddMonoid.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) Nat Nat.instAddMonoid)) (@AddMonoidAlgebra.semiring.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@Finsupp.instAddMonoid.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) Nat Nat.instAddMonoid)) (@AddMonoidAlgebra.algebra.{0, 0, 0} (ZMod p) (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0))) (@CommSemiring.toSemiring.{0} (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@Algebra.id.{0} (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@Finsupp.instAddMonoid.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) Nat Nat.instAddMonoid)) (@AddMonoidAlgebra.algebra.{0, 0, 0} (ZMod p) (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0))) (@CommSemiring.toSemiring.{0} (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@Algebra.id.{0} (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@Finsupp.instAddMonoid.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) Nat Nat.instAddMonoid)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_480 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_582 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → Semiring.{0} (@AddMonoidAlgebra.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) Nat ec73929_6895_1_18) (ec73929_6895_1_71 p ec_h0)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_461 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_584 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → Add.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_481 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_585 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → NonUnitalNonAssocSemiring.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) → AddCommMonoid.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_463 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_586 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → FunLike.{1, 1, 1} (@AlgHom.{0, 0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (ec73929_6895_1_59 p ec_h0) (ec73929_6895_1_155 B K H a p ec_h0) (ec73929_6895_1_151 B K H a p ec_h0) (ec73929_6895_1_181 B K H a p ec_h0) (ec73929_6895_1_178 B K H a p ec_h0)) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_458 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_587 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → NonUnitalNonAssocSemiring.{0} (@AddMonoidAlgebra.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_39 B K H a))) Nat ec73929_6895_1_18) (ec73929_6895_1_71 p ec_h0)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_491 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_588 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_498 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_589 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_462 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_590 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → Fact (Nat.Prime p) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_466 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_591 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @Algebra.{0, 0} Int (@AddMonoidAlgebra.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) Nat ec73929_6895_1_18) (ec73929_6895_1_71 p ec_h0)) Int.instCommSemiring (@AddMonoidAlgebra.semiring.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) Nat ec73929_6895_1_18) (ec73929_6895_1_71 p ec_h0) (ec73929_6895_1_135 B K H a)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_459 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_592 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_485 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_593 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_477 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_596 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (V : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0)) ↦ ec73929_6895_1_514 B K H a p ec_h0 V

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_597 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0) → ZMod p → ZMod p :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (V : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0)) ↦ ec73929_6895_1_513 B K H a p ec_h0 V

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_598 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (W' : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0)) ↦ ec73929_6895_1_592 B K H a p ec_h0 W'

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_599 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → Fact (Nat.Prime p) → (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) → @AlgHom.{0, 0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p)) (@AddMonoidAlgebra.semiring.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@Finsupp.instAddMonoid.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) Nat Nat.instAddMonoid)) (@CommSemiring.toSemiring.{0} (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@AddMonoidAlgebra.algebra.{0, 0, 0} (ZMod p) (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p)) (@CommSemiring.toSemiring.{0} (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@Algebra.id.{0} (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@Finsupp.instAddMonoid.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) Nat Nat.instAddMonoid)) (ec73929_6895_1_54 p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (x₀ : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) ↦ ec73929_6895_1_507 B K H a p ec_h0 x₀

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_600 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (V : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0)) ↦ ec73929_6895_1_505 B K H a p ec_h0 V

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_601 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (W' : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0)) ↦ ec73929_6895_1_472 B K H a p ec_h0 W'

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_602 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0) → ZMod p :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (V : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0)) ↦ ec73929_6895_1_504 B K H a p ec_h0 V

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_603 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → Fact (Nat.Prime p) → (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) → ZMod p :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (x₀ : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) ↦ ec73929_6895_1_506 B K H a p ec_h0 x₀

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_604 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → Fact (Nat.Prime p) → (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) → ZMod p :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (x₀ : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) ↦ ec73929_6895_1_502 B K H a p ec_h0 x₀

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_605 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → (I : Type) → Fintype.{0} I → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_247 B K H a) (ZMod p) (ec73929_6895_1_235 p ec_h0)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_247 B K H a) (ZMod p) (ec73929_6895_1_235 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (I : Type) (fin : Fintype.{0} I) ↦ ec73929_6895_1_510 B K H a p ec_h0 I fin

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_606 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → (I : Type) → Fintype.{0} I → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_247 B K H a) (ZMod p) (ec73929_6895_1_235 p ec_h0)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_247 B K H a) (ZMod p) (ec73929_6895_1_235 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (I : Type) (fin : Fintype.{0} I) ↦ ec73929_6895_1_509 B K H a p ec_h0 I fin

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_607 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0) → ZMod p :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (x₀ : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) (V : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0)) ↦ ec73929_6895_1_515 B K H a p ec_h0 x₀ V

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_608 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0) → ZMod p → ZMod p :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (x₀ : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) (V : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0)) ↦ ec73929_6895_1_516 B K H a p ec_h0 x₀ V

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_609 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → Fact (Nat.Prime p) → (I : Type) → Fintype.{0} I → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_247 B K H a) (ZMod p) (ec73929_6895_1_35 p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_247 B K H a) (ZMod p) (ec73929_6895_1_35 p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (I : Type) (fin : Fintype.{0} I) ↦ ec73929_6895_1_511 B K H a p ec_h0 I fin

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_610 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → (I : Type) → Fintype.{0} I → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_247 B K H a) (ZMod p) (ec73929_6895_1_235 p ec_h0)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_247 B K H a) (ZMod p) (ec73929_6895_1_235 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (I : Type) (fin : Fintype.{0} I) ↦ ec73929_6895_1_508 B K H a p ec_h0 I fin

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_612 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (W' : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0)) ↦ ec73929_6895_1_564 B K H a p ec_h0 (ec73929_6895_1_598 B K H a p ec_h0 W')

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_613 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (W' : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0)) ↦ ec73929_6895_1_479 B K H a p ec_h0 (ec73929_6895_1_601 B K H a p ec_h0 W')

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_614 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (W' : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0)) ↦ ec73929_6895_1_475 B K H a p ec_h0 (ec73929_6895_1_598 B K H a p ec_h0 W')

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_615 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (W' : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0)) ↦ ec73929_6895_1_564 B K H a p ec_h0 (ec73929_6895_1_593 B K H a p ec_h0 (ec73929_6895_1_598 B K H a p ec_h0 W'))

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_616 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (W' : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0)) ↦ ec73929_6895_1_564 B K H a p ec_h0 (ec73929_6895_1_614 B K H a p ec_h0 W')

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_617 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (W' : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0)) ↦ ec73929_6895_1_467 B K H a p ec_h0 (ec73929_6895_1_614 B K H a p ec_h0 W')

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_620 :
    (p : Nat) → Fact (Nat.Prime p) → CommSemiring.{0} (ZMod p) :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_517 p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_630 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_6895_1_538 B K H a

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_632 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → @MvPolynomial.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) Int Int.instCommSemiring :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_6895_1_532 B K H a

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_633 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → {σ : Type} → Nat → Prod.{0, 0} σ (Fin (ec73929_6895_1_39 B K H a)) → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ @ec73929_6895_1_533 B K H a

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_634 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_6895_1_530 B K H a

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_636 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) → Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_6895_1_537 B K H a

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_637 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Nat :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_6895_1_529 B K H a

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_638 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_6895_1_531 B K H a

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_639 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_6895_1_534 B K H a

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_641 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → Add.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ ec73929_6895_1_547 B K H a p

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_642 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Nat → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ ec73929_6895_1_543 B K H a p

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_643 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ ec73929_6895_1_552 B K H a p

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_646 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Nat → Nat :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ ec73929_6895_1_542 B K H a p

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_647 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → FunLike.{1, 1, 1} (@AlgHom.{0, 0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p)) (ZMod p) (ec73929_6895_1_35 p) (ec73929_6895_1_143 B K H a p) (ec73929_6895_1_55 p) (ec73929_6895_1_166 B K H a p) (ec73929_6895_1_54 p)) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p)) (ZMod p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ ec73929_6895_1_555 B K H a p

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_648 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ ec73929_6895_1_540 B K H a p

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_649 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Nat → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ ec73929_6895_1_551 B K H a p

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_650 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Nat → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ ec73929_6895_1_541 B K H a p

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_651 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Nat → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ ec73929_6895_1_544 B K H a p

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_653 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Nat → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ ec73929_6895_1_546 B K H a p

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_654 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Nat → Nat :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ ec73929_6895_1_554 B K H a p

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_656 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → Mul.{0} (@AddMonoidAlgebra.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_39 B K H a))) Nat ec73929_6895_1_18) (ec73929_6895_1_55 p)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ ec73929_6895_1_548 B K H a p

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_657 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → Fact (Nat.Prime p) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_590 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_658 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_588 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_659 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → Nat → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_576 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_660 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → Fact (Nat.Prime p) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_560 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_661 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → Mul.{0} (@AddMonoidAlgebra.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) Nat ec73929_6895_1_18) (ec73929_6895_1_71 p ec_h0)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_570 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_662 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @Algebra.{0, 0} Int (@AddMonoidAlgebra.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) Nat ec73929_6895_1_18) (ec73929_6895_1_71 p ec_h0)) Int.instCommSemiring (@AddMonoidAlgebra.semiring.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) Nat ec73929_6895_1_18) (ec73929_6895_1_71 p ec_h0) (ec73929_6895_1_135 B K H a)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_591 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_663 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → FunLike.{1, 1, 1} (@AlgHom.{0, 0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (ec73929_6895_1_59 p ec_h0) (ec73929_6895_1_155 B K H a p ec_h0) (ec73929_6895_1_151 B K H a p ec_h0) (ec73929_6895_1_181 B K H a p ec_h0) (ec73929_6895_1_178 B K H a p ec_h0)) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_586 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_665 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_574 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_666 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → NonUnitalNonAssocSemiring.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_575 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_667 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @DistribMulAction.{0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@Semiring.toMonoid.{0} (ZMod p) (ec73929_6895_1_71 p ec_h0)) (@AddCommMonoid.toAddMonoid.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@Semiring.toAddCommMonoid.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (ec73929_6895_1_155 B K H a p ec_h0))) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_566 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_668 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → {p_1 : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → Prop} → (@Exists.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) fun (x : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) ↦ p_1 x) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ @ec73929_6895_1_563 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_670 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → Add.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_584 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_671 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_564 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_672 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_578 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_673 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @Module.{0, 0} (ZMod p) (@AddMonoidAlgebra.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) Nat ec73929_6895_1_18) (ec73929_6895_1_71 p ec_h0)) (ec73929_6895_1_71 p ec_h0) (@AddMonoidAlgebra.instAddCommMonoid.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) Nat ec73929_6895_1_18) (ec73929_6895_1_71 p ec_h0)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_579 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_674 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → Fact (Nat.Prime p) → Int → OAI.NumberTheory.ABC.Witt.W.{0} p (ec73929_6895_1_39 B K H a) (ZMod p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_562 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_675 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → NonUnitalNonAssocSemiring.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_569 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_676 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → Fact (Nat.Prime p) → (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int) → Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → OAI.NumberTheory.ABC.Witt.W.{0} p (ec73929_6895_1_39 B K H a) (ZMod p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_577 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_677 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_561 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_678 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → Semiring.{0} (@AddMonoidAlgebra.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) Nat ec73929_6895_1_18) (ec73929_6895_1_71 p ec_h0)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_582 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_679 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_580 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_680 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @DistribMulAction.{0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@Semiring.toMonoid.{0} (ZMod p) (ec73929_6895_1_71 p ec_h0)) (@AddCommMonoid.toAddMonoid.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@Semiring.toAddCommMonoid.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (ec73929_6895_1_151 B K H a p ec_h0))) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_573 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_681 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_589 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_684 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_558 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_685 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → AddCommMonoid.{0} (@AddMonoidAlgebra.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) Nat ec73929_6895_1_18) (ec73929_6895_1_71 p ec_h0)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_571 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_686 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_592 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_687 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → NonUnitalNonAssocSemiring.{0} (@AddMonoidAlgebra.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) Nat ec73929_6895_1_18) (ec73929_6895_1_71 p ec_h0)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_568 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_688 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → Fact (Nat.Prime p) → (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) → @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → OAI.NumberTheory.ABC.Witt.W.{0} p (ec73929_6895_1_39 B K H a) (ZMod p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_557 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_689 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → NonUnitalNonAssocSemiring.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) → AddCommMonoid.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_585 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_690 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → NonUnitalNonAssocSemiring.{0} (@AddMonoidAlgebra.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_39 B K H a))) Nat ec73929_6895_1_18) (ec73929_6895_1_71 p ec_h0)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_587 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_691 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @AlgHom.{0, 0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a) (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a) (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0))) (@AddMonoidAlgebra.semiring.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@Finsupp.instAddMonoid.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) Nat Nat.instAddMonoid)) (@AddMonoidAlgebra.semiring.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@Finsupp.instAddMonoid.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) Nat Nat.instAddMonoid)) (@AddMonoidAlgebra.algebra.{0, 0, 0} (ZMod p) (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0))) (@CommSemiring.toSemiring.{0} (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@Algebra.id.{0} (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@Finsupp.instAddMonoid.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) Nat Nat.instAddMonoid)) (@AddMonoidAlgebra.algebra.{0, 0, 0} (ZMod p) (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0))) (@CommSemiring.toSemiring.{0} (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@Algebra.id.{0} (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@Finsupp.instAddMonoid.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) Nat Nat.instAddMonoid)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_581 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_692 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_559 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_694 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_593 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_695 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @Module.{0, 0} (ZMod p) (@AddMonoidAlgebra.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_39 B K H a))) Nat ec73929_6895_1_18) (ec73929_6895_1_71 p ec_h0)) (ec73929_6895_1_71 p ec_h0) (@AddMonoidAlgebra.instAddCommMonoid.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_39 B K H a))) Nat ec73929_6895_1_18) (ec73929_6895_1_71 p ec_h0)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_572 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_696 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (V : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0)) ↦ ec73929_6895_1_596 B K H a p ec_h0 V

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_697 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (W' : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0)) ↦ ec73929_6895_1_613 B K H a p ec_h0 W'

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_698 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (W' : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0)) ↦ ec73929_6895_1_601 B K H a p ec_h0 W'

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_699 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → Fact (Nat.Prime p) → (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) → ZMod p :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (x₀ : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) ↦ ec73929_6895_1_604 B K H a p ec_h0 x₀

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_700 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (V : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0)) ↦ ec73929_6895_1_600 B K H a p ec_h0 V

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_702 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0) → ZMod p → ZMod p :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (V : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0)) ↦ ec73929_6895_1_597 B K H a p ec_h0 V

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_703 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (W' : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0)) ↦ ec73929_6895_1_615 B K H a p ec_h0 W'

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_704 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (W' : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0)) ↦ ec73929_6895_1_616 B K H a p ec_h0 W'

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_705 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (W' : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0)) ↦ ec73929_6895_1_617 B K H a p ec_h0 W'

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_706 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → Fact (Nat.Prime p) → (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) → ZMod p :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (x₀ : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) ↦ ec73929_6895_1_603 B K H a p ec_h0 x₀

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_707 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0) → ZMod p :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (V : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0)) ↦ ec73929_6895_1_602 B K H a p ec_h0 V

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_708 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (W' : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0)) ↦ ec73929_6895_1_598 B K H a p ec_h0 W'

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_709 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (W' : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0)) ↦ ec73929_6895_1_614 B K H a p ec_h0 W'

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_710 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (W' : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0)) ↦ ec73929_6895_1_612 B K H a p ec_h0 W'

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_711 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → Fact (Nat.Prime p) → (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) → @AlgHom.{0, 0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p)) (@AddMonoidAlgebra.semiring.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@Finsupp.instAddMonoid.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) Nat Nat.instAddMonoid)) (@CommSemiring.toSemiring.{0} (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@AddMonoidAlgebra.algebra.{0, 0, 0} (ZMod p) (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p)) (@CommSemiring.toSemiring.{0} (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@Algebra.id.{0} (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@Finsupp.instAddMonoid.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) Nat Nat.instAddMonoid)) (ec73929_6895_1_54 p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (x₀ : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) ↦ ec73929_6895_1_599 B K H a p ec_h0 x₀

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_712 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → Fact (Nat.Prime p) → (I : Type) → Fintype.{0} I → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_247 B K H a) (ZMod p) (ec73929_6895_1_35 p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_247 B K H a) (ZMod p) (ec73929_6895_1_35 p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (I : Type) (fin : Fintype.{0} I) ↦ ec73929_6895_1_609 B K H a p ec_h0 I fin

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_713 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0) → ZMod p → ZMod p :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (x₀ : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) (V : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0)) ↦ ec73929_6895_1_608 B K H a p ec_h0 x₀ V

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_714 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → (I : Type) → Fintype.{0} I → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_247 B K H a) (ZMod p) (ec73929_6895_1_235 p ec_h0)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_247 B K H a) (ZMod p) (ec73929_6895_1_235 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (I : Type) (fin : Fintype.{0} I) ↦ ec73929_6895_1_606 B K H a p ec_h0 I fin

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_715 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → (I : Type) → Fintype.{0} I → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_247 B K H a) (ZMod p) (ec73929_6895_1_235 p ec_h0)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_247 B K H a) (ZMod p) (ec73929_6895_1_235 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (I : Type) (fin : Fintype.{0} I) ↦ ec73929_6895_1_605 B K H a p ec_h0 I fin

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_716 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0) → ZMod p :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (x₀ : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) (V : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0)) ↦ ec73929_6895_1_607 B K H a p ec_h0 x₀ V

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_717 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → (I : Type) → Fintype.{0} I → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_247 B K H a) (ZMod p) (ec73929_6895_1_235 p ec_h0)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_247 B K H a) (ZMod p) (ec73929_6895_1_235 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (I : Type) (fin : Fintype.{0} I) ↦ ec73929_6895_1_610 B K H a p ec_h0 I fin

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_726 :
    (p : Nat) → Fact (Nat.Prime p) → CommSemiring.{0} (ZMod p) :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_620 p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_731 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_6895_1_639 B K H a

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_732 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → {σ : Type} → Nat → Prod.{0, 0} σ (Fin (ec73929_6895_1_39 B K H a)) → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ @ec73929_6895_1_633 B K H a

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_733 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Nat :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_6895_1_637 B K H a

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_734 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_6895_1_630 B K H a

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_735 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_6895_1_634 B K H a

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_736 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → @MvPolynomial.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) Int Int.instCommSemiring :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_6895_1_632 B K H a

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_737 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) → Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_6895_1_636 B K H a

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_738 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_6895_1_638 B K H a

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_740 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Nat → Nat :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ ec73929_6895_1_654 B K H a p

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_741 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ ec73929_6895_1_643 B K H a p

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_742 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Nat → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ ec73929_6895_1_642 B K H a p

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_743 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → Add.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ ec73929_6895_1_641 B K H a p

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_744 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → Mul.{0} (@AddMonoidAlgebra.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_39 B K H a))) Nat ec73929_6895_1_18) (ec73929_6895_1_55 p)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ ec73929_6895_1_656 B K H a p

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_748 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Nat → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ ec73929_6895_1_650 B K H a p

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_749 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Nat → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ ec73929_6895_1_653 B K H a p

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_751 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → FunLike.{1, 1, 1} (@AlgHom.{0, 0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p)) (ZMod p) (ec73929_6895_1_35 p) (ec73929_6895_1_143 B K H a p) (ec73929_6895_1_55 p) (ec73929_6895_1_166 B K H a p) (ec73929_6895_1_54 p)) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p)) (ZMod p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ ec73929_6895_1_647 B K H a p

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_752 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ ec73929_6895_1_648 B K H a p

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_753 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Nat → Nat :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ ec73929_6895_1_646 B K H a p

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_754 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Nat → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ ec73929_6895_1_649 B K H a p

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_756 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Nat → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ ec73929_6895_1_651 B K H a p

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_757 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → AddCommMonoid.{0} (@AddMonoidAlgebra.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) Nat ec73929_6895_1_18) (ec73929_6895_1_71 p ec_h0)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_685 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_758 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → NonUnitalNonAssocSemiring.{0} (@AddMonoidAlgebra.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) Nat ec73929_6895_1_18) (ec73929_6895_1_71 p ec_h0)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_687 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_760 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → Fact (Nat.Prime p) → (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int) → Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → OAI.NumberTheory.ABC.Witt.W.{0} p (ec73929_6895_1_39 B K H a) (ZMod p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_676 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_761 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → Fact (Nat.Prime p) → Int → OAI.NumberTheory.ABC.Witt.W.{0} p (ec73929_6895_1_39 B K H a) (ZMod p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_674 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_762 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_665 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_763 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @Algebra.{0, 0} Int (@AddMonoidAlgebra.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) Nat ec73929_6895_1_18) (ec73929_6895_1_71 p ec_h0)) Int.instCommSemiring (@AddMonoidAlgebra.semiring.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) Nat ec73929_6895_1_18) (ec73929_6895_1_71 p ec_h0) (ec73929_6895_1_135 B K H a)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_662 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_764 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_686 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_765 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_677 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_766 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @DistribMulAction.{0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@Semiring.toMonoid.{0} (ZMod p) (ec73929_6895_1_71 p ec_h0)) (@AddCommMonoid.toAddMonoid.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@Semiring.toAddCommMonoid.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (ec73929_6895_1_151 B K H a p ec_h0))) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_680 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_767 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_679 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_768 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → Mul.{0} (@AddMonoidAlgebra.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) Nat ec73929_6895_1_18) (ec73929_6895_1_71 p ec_h0)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_661 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_769 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → Semiring.{0} (@AddMonoidAlgebra.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) Nat ec73929_6895_1_18) (ec73929_6895_1_71 p ec_h0)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_678 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_771 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_672 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_772 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → FunLike.{1, 1, 1} (@AlgHom.{0, 0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (ec73929_6895_1_59 p ec_h0) (ec73929_6895_1_155 B K H a p ec_h0) (ec73929_6895_1_151 B K H a p ec_h0) (ec73929_6895_1_181 B K H a p ec_h0) (ec73929_6895_1_178 B K H a p ec_h0)) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_663 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_774 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_671 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_775 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_681 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_776 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → NonUnitalNonAssocSemiring.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_666 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_777 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → Fact (Nat.Prime p) → (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) → @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → OAI.NumberTheory.ABC.Witt.W.{0} p (ec73929_6895_1_39 B K H a) (ZMod p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_688 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_778 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_694 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_779 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → NonUnitalNonAssocSemiring.{0} (@AddMonoidAlgebra.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_39 B K H a))) Nat ec73929_6895_1_18) (ec73929_6895_1_71 p ec_h0)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_690 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_780 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @DistribMulAction.{0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@Semiring.toMonoid.{0} (ZMod p) (ec73929_6895_1_71 p ec_h0)) (@AddCommMonoid.toAddMonoid.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@Semiring.toAddCommMonoid.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (ec73929_6895_1_155 B K H a p ec_h0))) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_667 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_781 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_684 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_784 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → Add.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_670 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_785 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_692 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_786 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → {p_1 : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → Prop} → (@Exists.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) fun (x : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) ↦ p_1 x) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ @ec73929_6895_1_668 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_787 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → NonUnitalNonAssocSemiring.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_675 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_788 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → Fact (Nat.Prime p) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_657 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_789 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → Nat → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_659 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_790 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_658 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_791 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @AlgHom.{0, 0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a) (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a) (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0))) (@AddMonoidAlgebra.semiring.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@Finsupp.instAddMonoid.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) Nat Nat.instAddMonoid)) (@AddMonoidAlgebra.semiring.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@Finsupp.instAddMonoid.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) Nat Nat.instAddMonoid)) (@AddMonoidAlgebra.algebra.{0, 0, 0} (ZMod p) (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0))) (@CommSemiring.toSemiring.{0} (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@Algebra.id.{0} (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@Finsupp.instAddMonoid.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) Nat Nat.instAddMonoid)) (@AddMonoidAlgebra.algebra.{0, 0, 0} (ZMod p) (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0))) (@CommSemiring.toSemiring.{0} (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@Algebra.id.{0} (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@Finsupp.instAddMonoid.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) Nat Nat.instAddMonoid)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_691 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_792 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → NonUnitalNonAssocSemiring.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) → AddCommMonoid.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_689 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_793 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @Module.{0, 0} (ZMod p) (@AddMonoidAlgebra.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_39 B K H a))) Nat ec73929_6895_1_18) (ec73929_6895_1_71 p ec_h0)) (ec73929_6895_1_71 p ec_h0) (@AddMonoidAlgebra.instAddCommMonoid.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_39 B K H a))) Nat ec73929_6895_1_18) (ec73929_6895_1_71 p ec_h0)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_695 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_794 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @Module.{0, 0} (ZMod p) (@AddMonoidAlgebra.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) Nat ec73929_6895_1_18) (ec73929_6895_1_71 p ec_h0)) (ec73929_6895_1_71 p ec_h0) (@AddMonoidAlgebra.instAddCommMonoid.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) Nat ec73929_6895_1_18) (ec73929_6895_1_71 p ec_h0)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_673 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_795 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → Fact (Nat.Prime p) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_660 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_796 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (V : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0)) ↦ ec73929_6895_1_696 B K H a p ec_h0 V

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_797 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (W' : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0)) ↦ ec73929_6895_1_703 B K H a p ec_h0 W'

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_798 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (W' : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0)) ↦ ec73929_6895_1_704 B K H a p ec_h0 W'

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_799 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → Fact (Nat.Prime p) → (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) → @AlgHom.{0, 0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p)) (@AddMonoidAlgebra.semiring.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@Finsupp.instAddMonoid.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) Nat Nat.instAddMonoid)) (@CommSemiring.toSemiring.{0} (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@AddMonoidAlgebra.algebra.{0, 0, 0} (ZMod p) (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p)) (@CommSemiring.toSemiring.{0} (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@Algebra.id.{0} (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@Finsupp.instAddMonoid.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) Nat Nat.instAddMonoid)) (ec73929_6895_1_54 p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (x₀ : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) ↦ ec73929_6895_1_711 B K H a p ec_h0 x₀

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_800 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0) → ZMod p → ZMod p :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (V : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0)) ↦ ec73929_6895_1_702 B K H a p ec_h0 V

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_801 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (W' : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0)) ↦ ec73929_6895_1_710 B K H a p ec_h0 W'

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_802 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (W' : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0)) ↦ ec73929_6895_1_709 B K H a p ec_h0 W'

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_803 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → Fact (Nat.Prime p) → (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) → ZMod p :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (x₀ : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) ↦ ec73929_6895_1_706 B K H a p ec_h0 x₀

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_804 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (W' : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0)) ↦ ec73929_6895_1_698 B K H a p ec_h0 W'

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_805 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (V : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0)) ↦ ec73929_6895_1_700 B K H a p ec_h0 V

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_806 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (W' : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0)) ↦ ec73929_6895_1_705 B K H a p ec_h0 W'

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_807 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → Fact (Nat.Prime p) → (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) → ZMod p :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (x₀ : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) ↦ ec73929_6895_1_699 B K H a p ec_h0 x₀

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_808 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0) → ZMod p :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (V : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0)) ↦ ec73929_6895_1_707 B K H a p ec_h0 V

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_809 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (W' : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0)) ↦ ec73929_6895_1_708 B K H a p ec_h0 W'

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_810 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0) → ZMod p → ZMod p :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (x₀ : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) (V : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0)) ↦ ec73929_6895_1_713 B K H a p ec_h0 x₀ V

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_811 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0) → ZMod p :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (x₀ : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) (V : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0)) ↦ ec73929_6895_1_716 B K H a p ec_h0 x₀ V

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_812 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → (I : Type) → Fintype.{0} I → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_247 B K H a) (ZMod p) (ec73929_6895_1_235 p ec_h0)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_247 B K H a) (ZMod p) (ec73929_6895_1_235 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (I : Type) (fin : Fintype.{0} I) ↦ ec73929_6895_1_714 B K H a p ec_h0 I fin

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_813 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → Fact (Nat.Prime p) → (I : Type) → Fintype.{0} I → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_247 B K H a) (ZMod p) (ec73929_6895_1_35 p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_247 B K H a) (ZMod p) (ec73929_6895_1_35 p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (I : Type) (fin : Fintype.{0} I) ↦ ec73929_6895_1_712 B K H a p ec_h0 I fin

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_814 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → (I : Type) → Fintype.{0} I → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_247 B K H a) (ZMod p) (ec73929_6895_1_235 p ec_h0)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_247 B K H a) (ZMod p) (ec73929_6895_1_235 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (I : Type) (fin : Fintype.{0} I) ↦ ec73929_6895_1_715 B K H a p ec_h0 I fin

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_815 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → (I : Type) → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) → I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (I : Type) (M : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) (Y : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) (i : I) ↦ ec73929_6895_1_781 B K H a p ec_h0 (M i) (Y i)

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_816 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → (I : Type) → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) → I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (I : Type) (M : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) (Y : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) (x : I) ↦ ec73929_6895_1_764 B K H a p ec_h0 (ec73929_6895_1_781 B K H a p ec_h0 (M x) (Y x))

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_817 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → (I : Type) → Fintype.{0} I → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_247 B K H a) (ZMod p) (ec73929_6895_1_235 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (I : Type) (fin : Fintype.{0} I) (M : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) (Y : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) ↦ ec73929_6895_1_717 B K H a p ec_h0 I fin (ec73929_6895_1_815 B K H a p ec_h0 I M Y)

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_818 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → (I : Type) → Fintype.{0} I → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (I : Type) (fin : Fintype.{0} I) (M : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) (Y : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) ↦ ec73929_6895_1_764 B K H a p ec_h0 (ec73929_6895_1_817 B K H a p ec_h0 I fin M Y)

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_819 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → (I : Type) → Fintype.{0} I → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_247 B K H a) (ZMod p) (ec73929_6895_1_235 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (I : Type) (fin : Fintype.{0} I) (M : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) (Y : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) ↦ ec73929_6895_1_814 B K H a p ec_h0 I fin (ec73929_6895_1_816 B K H a p ec_h0 I M Y)

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_820 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → (I : Type) → Fintype.{0} I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0) → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (I : Type) (fin : Fintype.{0} I) (W' : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0)) (M : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) (Y : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) ↦ ec73929_6895_1_697 B K H a p ec_h0 W' (ec73929_6895_1_817 B K H a p ec_h0 I fin M Y)

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_821 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → (I : Type) → Fintype.{0} I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0) → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (I : Type) (fin : Fintype.{0} I) (W' : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0)) (M : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) (Y : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) ↦ ec73929_6895_1_764 B K H a p ec_h0 (ec73929_6895_1_820 B K H a p ec_h0 I fin W' M Y)

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_822 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → (I : Type) → Fintype.{0} I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0) → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (I : Type) (fin : Fintype.{0} I) (W' : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0)) (M : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) (Y : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) ↦ ec73929_6895_1_752 B K H a p (ec73929_6895_1_821 B K H a p ec_h0 I fin W' M Y)

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_823 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → (I : Type) → Fintype.{0} I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0) → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (I : Type) (fin : Fintype.{0} I) (W' : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0)) (M : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) (Y : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) ↦ ec73929_6895_1_774 B K H a p ec_h0 (ec73929_6895_1_764 B K H a p ec_h0 (ec73929_6895_1_804 B K H a p ec_h0 W')) (ec73929_6895_1_818 B K H a p ec_h0 I fin M Y)

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_836 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → {σ : Type} → Nat → Prod.{0, 0} σ (Fin (ec73929_6895_1_39 B K H a)) → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ @ec73929_6895_1_732 B K H a

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_837 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → @MvPolynomial.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) Int Int.instCommSemiring :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_6895_1_736 B K H a

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_838 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_6895_1_731 B K H a

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_839 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_6895_1_735 B K H a

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_842 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_6895_1_738 B K H a

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_843 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Nat :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_6895_1_733 B K H a

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_844 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_6895_1_734 B K H a

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_845 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) → Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_6895_1_737 B K H a

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_846 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Nat → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ ec73929_6895_1_749 B K H a p

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_848 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Nat → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ ec73929_6895_1_742 B K H a p

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_850 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → FunLike.{1, 1, 1} (@AlgHom.{0, 0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p)) (ZMod p) (ec73929_6895_1_35 p) (ec73929_6895_1_143 B K H a p) (ec73929_6895_1_55 p) (ec73929_6895_1_166 B K H a p) (ec73929_6895_1_54 p)) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p)) (ZMod p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ ec73929_6895_1_751 B K H a p

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_851 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Nat → Nat :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ ec73929_6895_1_740 B K H a p

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_852 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → Add.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ ec73929_6895_1_743 B K H a p

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_853 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Nat → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ ec73929_6895_1_748 B K H a p

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_855 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Nat → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ ec73929_6895_1_754 B K H a p

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_856 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ ec73929_6895_1_752 B K H a p

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_857 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → Mul.{0} (@AddMonoidAlgebra.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_39 B K H a))) Nat ec73929_6895_1_18) (ec73929_6895_1_55 p)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ ec73929_6895_1_744 B K H a p

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_858 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Nat → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ ec73929_6895_1_756 B K H a p

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_860 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Nat → Nat :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ ec73929_6895_1_753 B K H a p

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_861 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ ec73929_6895_1_741 B K H a p

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_863 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @DistribMulAction.{0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@Semiring.toMonoid.{0} (ZMod p) (ec73929_6895_1_71 p ec_h0)) (@AddCommMonoid.toAddMonoid.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@Semiring.toAddCommMonoid.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (ec73929_6895_1_155 B K H a p ec_h0))) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_780 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_865 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → Mul.{0} (@AddMonoidAlgebra.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) Nat ec73929_6895_1_18) (ec73929_6895_1_71 p ec_h0)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_768 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_866 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → AddCommMonoid.{0} (@AddMonoidAlgebra.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) Nat ec73929_6895_1_18) (ec73929_6895_1_71 p ec_h0)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_757 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_867 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → Fact (Nat.Prime p) → (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int) → Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → OAI.NumberTheory.ABC.Witt.W.{0} p (ec73929_6895_1_39 B K H a) (ZMod p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_760 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_868 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → Fact (Nat.Prime p) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_788 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_869 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → NonUnitalNonAssocSemiring.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_787 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_870 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @Module.{0, 0} (ZMod p) (@AddMonoidAlgebra.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) Nat ec73929_6895_1_18) (ec73929_6895_1_71 p ec_h0)) (ec73929_6895_1_71 p ec_h0) (@AddMonoidAlgebra.instAddCommMonoid.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) Nat ec73929_6895_1_18) (ec73929_6895_1_71 p ec_h0)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_794 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_871 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @Module.{0, 0} (ZMod p) (@AddMonoidAlgebra.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_39 B K H a))) Nat ec73929_6895_1_18) (ec73929_6895_1_71 p ec_h0)) (ec73929_6895_1_71 p ec_h0) (@AddMonoidAlgebra.instAddCommMonoid.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_39 B K H a))) Nat ec73929_6895_1_18) (ec73929_6895_1_71 p ec_h0)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_793 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_873 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → NonUnitalNonAssocSemiring.{0} (@AddMonoidAlgebra.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) Nat ec73929_6895_1_18) (ec73929_6895_1_71 p ec_h0)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_758 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_874 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_767 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_875 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → Fact (Nat.Prime p) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_795 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_876 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_775 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_877 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_765 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_878 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → Add.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_784 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_879 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @Algebra.{0, 0} Int (@AddMonoidAlgebra.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) Nat ec73929_6895_1_18) (ec73929_6895_1_71 p ec_h0)) Int.instCommSemiring (@AddMonoidAlgebra.semiring.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) Nat ec73929_6895_1_18) (ec73929_6895_1_71 p ec_h0) (ec73929_6895_1_135 B K H a)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_763 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_880 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → Fact (Nat.Prime p) → (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) → @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → OAI.NumberTheory.ABC.Witt.W.{0} p (ec73929_6895_1_39 B K H a) (ZMod p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_777 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_881 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → NonUnitalNonAssocSemiring.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_776 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_882 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_778 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_883 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → Nat → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_789 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_884 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_771 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_885 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_781 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_886 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → Semiring.{0} (@AddMonoidAlgebra.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) Nat ec73929_6895_1_18) (ec73929_6895_1_71 p ec_h0)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_769 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_887 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → NonUnitalNonAssocSemiring.{0} (@AddMonoidAlgebra.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_39 B K H a))) Nat ec73929_6895_1_18) (ec73929_6895_1_71 p ec_h0)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_779 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_888 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → FunLike.{1, 1, 1} (@AlgHom.{0, 0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (ec73929_6895_1_59 p ec_h0) (ec73929_6895_1_155 B K H a p ec_h0) (ec73929_6895_1_151 B K H a p ec_h0) (ec73929_6895_1_181 B K H a p ec_h0) (ec73929_6895_1_178 B K H a p ec_h0)) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_772 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_889 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_785 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_890 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → Fact (Nat.Prime p) → Int → OAI.NumberTheory.ABC.Witt.W.{0} p (ec73929_6895_1_39 B K H a) (ZMod p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_761 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_891 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_764 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_892 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → {p_1 : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → Prop} → (@Exists.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) fun (x : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) ↦ p_1 x) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ @ec73929_6895_1_786 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_893 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @DistribMulAction.{0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@Semiring.toMonoid.{0} (ZMod p) (ec73929_6895_1_71 p ec_h0)) (@AddCommMonoid.toAddMonoid.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@Semiring.toAddCommMonoid.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (ec73929_6895_1_151 B K H a p ec_h0))) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_766 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_895 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → NonUnitalNonAssocSemiring.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) → AddCommMonoid.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_792 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_897 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @AlgHom.{0, 0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a) (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a) (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0))) (@AddMonoidAlgebra.semiring.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@Finsupp.instAddMonoid.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) Nat Nat.instAddMonoid)) (@AddMonoidAlgebra.semiring.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@Finsupp.instAddMonoid.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) Nat Nat.instAddMonoid)) (@AddMonoidAlgebra.algebra.{0, 0, 0} (ZMod p) (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0))) (@CommSemiring.toSemiring.{0} (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@Algebra.id.{0} (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@Finsupp.instAddMonoid.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) Nat Nat.instAddMonoid)) (@AddMonoidAlgebra.algebra.{0, 0, 0} (ZMod p) (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0))) (@CommSemiring.toSemiring.{0} (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@Algebra.id.{0} (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@Finsupp.instAddMonoid.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) Nat Nat.instAddMonoid)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_791 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_899 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_762 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_900 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_790 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_901 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (V : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0)) ↦ ec73929_6895_1_805 B K H a p ec_h0 V

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_902 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (W' : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0)) ↦ ec73929_6895_1_806 B K H a p ec_h0 W'

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_903 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (W' : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0)) ↦ ec73929_6895_1_802 B K H a p ec_h0 W'

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_904 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (W' : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0)) ↦ ec73929_6895_1_801 B K H a p ec_h0 W'

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_905 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (W' : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0)) ↦ ec73929_6895_1_804 B K H a p ec_h0 W'

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_906 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0) → ZMod p → ZMod p :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (V : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0)) ↦ ec73929_6895_1_800 B K H a p ec_h0 V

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
theorem ec27162_8072_1_5356 :
    ∀ (H K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18114572) ec27162_8072_1_186 (ec27162_8072_1_1307 H K)) ec27162_8072_1_276 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_186 (nat_lit 1)) :=
  fun (H K : Real) ↦ ec27162_8072_1_5056 H K

omit g in
theorem ec27162_8072_1_5358 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 45035996273705012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45035996273705012) ec27162_8072_1_336 (ec27162_8072_1_1749 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45035996273705012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 45035996273705012) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45035996273705012) ec27162_8072_1_336 (ec27162_8072_1_1749 H K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_336 d) :=
  fun (H K : Real) ↦ ec27162_8072_1_5106 H K

omit g in
theorem ec27162_8072_1_5360 :
    ∀ (H B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22356520) ec27162_8072_1_452 (ec27162_8072_1_2115 H B)) ec27162_8072_1_276 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_452 (nat_lit 1)) :=
  fun (H B : Real) ↦ ec27162_8072_1_5049 H B

omit g in
theorem ec27162_8072_1_5363 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 45035996273705080) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45035996273705080) ec27162_8072_1_501 (ec27162_8072_1_2305 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45035996273705080) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 45035996273705080) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45035996273705080) ec27162_8072_1_501 (ec27162_8072_1_2305 H K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_501 d) :=
  fun (H K : Real) ↦ ec27162_8072_1_5162 H K

omit g in
theorem ec27162_8072_1_5372 :
    ∀ (H B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22356520) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22356520) ec27162_8072_1_452 (ec27162_8072_1_2115 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22356520) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22356520) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22356520) ec27162_8072_1_452 (ec27162_8072_1_2115 H B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_452 d) :=
  fun (H B : Real) ↦ ec27162_8072_1_5156 H B

omit g in
theorem ec27162_8072_1_5377 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18114680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18114680) ec27162_8072_1_466 (ec27162_8072_1_2307 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18114680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18114680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18114680) ec27162_8072_1_466 (ec27162_8072_1_2307 H K)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_466 d) :=
  fun (H K : Real) ↦ ec27162_8072_1_5095 H K

omit g in
theorem ec27162_8072_1_5378 :
    ∀ (H B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1962504) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1962504) ec27162_8072_1_471 (ec27162_8072_1_1755 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1962504) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1962504) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1962504) ec27162_8072_1_471 (ec27162_8072_1_1755 H B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_471 d) :=
  fun (H B : Real) ↦ ec27162_8072_1_5151 H B

omit g in
theorem ec27162_8072_1_5380 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18114612) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18114612) ec27162_8072_1_368 (ec27162_8072_1_1748 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18114612) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18114612) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18114612) ec27162_8072_1_368 (ec27162_8072_1_1748 H K)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_368 d) :=
  fun (H K : Real) ↦ ec27162_8072_1_5111 H K

omit g in
theorem ec27162_8072_1_5381 :
    ∀ (H K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18114680) ec27162_8072_1_466 (ec27162_8072_1_2307 H K)) ec27162_8072_1_276 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_466 (nat_lit 1)) :=
  fun (H K : Real) ↦ ec27162_8072_1_5075 H K

omit g in
theorem ec27162_8072_1_5386 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 45035996273705080) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45035996273705080) ec27162_8072_1_501 (ec27162_8072_1_2305 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45035996273705080) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 45035996273705080) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45035996273705080) ec27162_8072_1_501 (ec27162_8072_1_2305 H K)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_501 d) :=
  fun (H K : Real) ↦ ec27162_8072_1_5147 H K

/-! ## Lift -/

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation
end
end


