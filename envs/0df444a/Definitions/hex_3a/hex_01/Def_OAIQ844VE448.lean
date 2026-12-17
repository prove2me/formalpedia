-- Prove2me | Definitions.hex_3a.hex_01.Def_OAIQ844VE448
-- name    : OAIQ844VE448
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-17T00:04:53.157413+00:00
-- url     : https://prove2.me/theorems/3a01caea-c4e2-5822-a7d2-fa194b983f33
-- title:
--   Definitions bundle OAIQ844VE448 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 158 declarations of OpenAI's Lean: 149 definitions and 9 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_547`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_552`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_566`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_575`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_724`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_1000`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_1001`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_1003`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_163`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_1814`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_1821`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_1822`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_186`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_201`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_221`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_228`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_239`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_247`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_251`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_260`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_269`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_275`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_285`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_291`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_296`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_300`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_304`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_318`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_337`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_341`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_709`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_735`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_740`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_757`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_758`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_760`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_781`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_782`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_793`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_794` and 109 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_GluingCorrection`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/GluingCorrection.lean), [`EffectiveVojta_Obstruction_HermiteCost`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/HermiteCost.lean), [`EffectiveVojta_Obstruction_PaddedPath`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/PaddedPath.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE440`, `OAIQ844VE441`, `OAIQ844VE442` and `OAIQ844VE444` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE454`, `OAIQ844VE456`, `OAIQ844VE457`, `OAIQ844VE458` and `OAIQ844VE459`.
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
import Definitions.hex_70.hex_ce.Def_OAIQ844VE440
import Definitions.hex_d5.hex_fd.Def_OAIQ844VE441
import Definitions.hex_33.hex_a9.Def_OAIQ844VE442
import Definitions.hex_8b.hex_b5.Def_OAIQ844VE444

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_GluingCorrection
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instIsOrderedAddMonoid _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instModuleR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingZ _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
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
theorem ec73929_6895_1_1661 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (x₀ : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) (ne : @Ne.{1} (ZMod p) (@Int.cast.{0} (ZMod p) (@AddGroupWithOne.toIntCast.{0} (ZMod p) (@Ring.toAddGroupWithOne.{0} (ZMod p) (@DivisionRing.toRing.{0} (ZMod p) (@Field.toDivisionRing.{0} (ZMod p) (@ZMod.instField p ec_h0))))) (x₀ (@Option.none.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))))) (@OfNat.ofNat.{0} (ZMod p) (nat_lit 0) (@Zero.toOfNat0.{0} (ZMod p) (@MulZeroClass.toZero.{0} (ZMod p) (@instMulZeroClassOfSemiring.{0} (ZMod p) (@CommSemiring.toSemiring.{0} (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0))))))))) (I : Type) (fin : Fintype.{0} I) (V : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0)) (M : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) (Y : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) (Z : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_733 B K H a) (ZMod p) (ec73929_6895_1_726 p ec_h0)), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_843 B K H a))) (ZMod p) (ec73929_6895_1_830 p ec_h0) (@ec73929_6895_1_836 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_855 B K H a p)) V → ∀ (hM : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1046 B K H a))) (ZMod p) (ec73929_6895_1_1036 p ec_h0) (@ec73929_6895_1_1047 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_1063 B K H a p)) (M i)) (hY : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1147 B K H a))) (ZMod p) (ec73929_6895_1_1142 p ec_h0) (@ec73929_6895_1_1151 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_1168 B K H a p)) (Y i)) (hZ : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1257 B K H a))) (ZMod p) (ec73929_6895_1_1239 p ec_h0) (@ec73929_6895_1_1254 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_1258 B K H a p)) (Z i)), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1352 B K H a))) (ZMod p) (ec73929_6895_1_1345 p ec_h0) (@OAI.NumberTheory.ABC.Witt.scaledWt.{0} (ec73929_6895_1_1352 B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p (ec73929_6895_1_1353 B K H a)) (ec73929_6895_1_49 (ec73929_6895_1_1354 B K H a) (ec73929_6895_1_1367 B K H a p)) V → ∀ (y : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1459 B K H a))) (ZMod p) (ec73929_6895_1_1441 p ec_h0) (@OAI.NumberTheory.ABC.Witt.scaledWt.{0} (ec73929_6895_1_1459 B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p (ec73929_6895_1_1457 B K H a)) (ec73929_6895_1_49 (ec73929_6895_1_50 (ec73929_6895_1_1457 B K H a (ec73929_6895_1_63 B K H a)) (ec73929_6895_1_83 B)) (ec73929_6895_1_1367 B K H a p)) (Y i)), @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_6895_1_1553 B K H a) p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_1555 B K H a) (ec73929_6895_1_86 B) (@HSub.hSub.{0, 0, 0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_1553 B K H a) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_1553 B K H a) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_1553 B K H a) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@instHSub.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_1553 B K H a) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@SubNegMonoid.toSub.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_1553 B K H a) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@AddGroup.toSubNegMonoid.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_1553 B K H a) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@AddGroupWithOne.toAddGroup.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_1553 B K H a) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@Ring.toAddGroupWithOne.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_1553 B K H a) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@AddMonoidAlgebra.ring.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_1553 B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommRing.toRing.{0} (ZMod p) (ZMod.commRing p)) (@Finsupp.instAddMonoid.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_1553 B K H a))) Nat Nat.instAddMonoid))))))) (ec73929_6895_1_1613 B K H a p ec_h0 V) (ec73929_6895_1_1639 B K H a p ec_h0 g x₀ ne I fin M Y Z hM hY hZ y)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (x₀ : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) (ne : @Ne.{1} (ZMod p) (@Int.cast.{0} (ZMod p) (@AddGroupWithOne.toIntCast.{0} (ZMod p) (@Ring.toAddGroupWithOne.{0} (ZMod p) (@DivisionRing.toRing.{0} (ZMod p) (@Field.toDivisionRing.{0} (ZMod p) (@ZMod.instField p ec_h0))))) (x₀ (@Option.none.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))))) (@OfNat.ofNat.{0} (ZMod p) (nat_lit 0) (@Zero.toOfNat0.{0} (ZMod p) (@MulZeroClass.toZero.{0} (ZMod p) (@instMulZeroClassOfSemiring.{0} (ZMod p) (@CommSemiring.toSemiring.{0} (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0))))))))) (I : Type) (fin : Fintype.{0} I) (V : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0)) (M : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) (Y : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) (Z : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_733 B K H a) (ZMod p) (ec73929_6895_1_726 p ec_h0)) (hV : @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_843 B K H a))) (ZMod p) (ec73929_6895_1_830 p ec_h0) (@ec73929_6895_1_836 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_855 B K H a p)) V) (hM : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1046 B K H a))) (ZMod p) (ec73929_6895_1_1036 p ec_h0) (@ec73929_6895_1_1047 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_1063 B K H a p)) (M i)) (hY : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1147 B K H a))) (ZMod p) (ec73929_6895_1_1142 p ec_h0) (@ec73929_6895_1_1151 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_1168 B K H a p)) (Y i)) (hZ : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1257 B K H a))) (ZMod p) (ec73929_6895_1_1239 p ec_h0) (@ec73929_6895_1_1254 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_1258 B K H a p)) (Z i)) (v : @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1352 B K H a))) (ZMod p) (ec73929_6895_1_1345 p ec_h0) (@OAI.NumberTheory.ABC.Witt.scaledWt.{0} (ec73929_6895_1_1352 B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p (ec73929_6895_1_1353 B K H a)) (ec73929_6895_1_49 (ec73929_6895_1_1354 B K H a) (ec73929_6895_1_1367 B K H a p)) V) (y : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1459 B K H a))) (ZMod p) (ec73929_6895_1_1441 p ec_h0) (@OAI.NumberTheory.ABC.Witt.scaledWt.{0} (ec73929_6895_1_1459 B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p (ec73929_6895_1_1457 B K H a)) (ec73929_6895_1_49 (ec73929_6895_1_50 (ec73929_6895_1_1457 B K H a (ec73929_6895_1_63 B K H a)) (ec73929_6895_1_83 B)) (ec73929_6895_1_1367 B K H a p)) (Y i)) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds.sub (ec73929_6895_1_1553 B K H a) p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_1555 B K H a) (ec73929_6895_1_86 B) (ec73929_6895_1_1613 B K H a p ec_h0 V) (ec73929_6895_1_1639 B K H a p ec_h0 g x₀ ne I fin M Y Z hM hY hZ y) (@ec73929_6895_1_1560 B K H a p (ec73929_6895_1_1558 B K H a) (ec73929_6895_1_149 B) (ec73929_6895_1_1555 B K H a) (ec73929_6895_1_86 B) (ec73929_6895_1_1613 B K H a p ec_h0 V) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.cost B K H a p ec_h0 g V hV (ec73929_6895_1_1354 B K H a) v) (@LE.le.trans.{0} Real Real.instPreorder (ec73929_6895_1_1558 B K H a) (ec73929_6895_1_31 (@instHAdd.{0} Real (@AddZero.toAdd.{0} Real (@AddZeroClass.toAddZero.{0} Real ec73929_6895_1_4))) (ec73929_6895_1_86 B) (ec73929_6895_1_1558 B K H a)) (ec73929_6895_1_1555 B K H a) (@le_add_of_nonneg_left.{0} Real ec73929_6895_1_4 (@Preorder.toLE.{0} Real Real.instPreorder) (@IsOrderedAddMonoid.toAddRightMono.{0} Real Real.instAddCommMonoid Real.instPreorder Real.instIsOrderedAddMonoid) (ec73929_6895_1_1558 B K H a) (ec73929_6895_1_86 B) (ec73929_6895_1_164 B K H g)) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.room B K H a g)) (ec73929_6895_1_1556 B K H g)) (@ec73929_6895_1_1575 B K H a p (ec73929_6895_1_1555 B K H a) (ec73929_6895_1_86 B) I fin (ec73929_6895_1_1636 B K H a p ec_h0 g x₀ ne I M Y Z hM hY hZ y) fun (i : I) ↦ @And.left (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_6895_1_1553 B K H a) p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_1555 B K H a) (ec73929_6895_1_86 B) (ec73929_6895_1_1636 B K H a p ec_h0 g x₀ ne I M Y Z hM hY hZ y i)) (And (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_6895_1_1553 B K H a) p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_1543 B K) (ec73929_6895_1_86 B) (ec73929_6895_1_1652 B K H a p ec_h0 g x₀ ne I M Y Z hM hY hZ y i)) (And (@Eq.{1} (ZMod p) (ec73929_6895_1_1614 B K H a p ec_h0 x₀ (ec73929_6895_1_1636 B K H a p ec_h0 g x₀ ne I M Y Z hM hY hZ y i)) (ec73929_6895_1_1549 p ec_h0)) (∀ (x : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int), @OAI.NumberTheory.ABC.Witt.Jet.{0, 0} p (ec73929_6895_1_1553 B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ZMod p) (ZMod.commRing p) ec_h0 (ec73929_6895_1_1579 B K H a p ec_h0 (ec73929_6895_1_1559 B K H a x)) (ec73929_6895_1_1574 B K H a p) (Y i) (ec73929_6895_1_1606 B K H a p ec_h0 (Z i)) → @OAI.NumberTheory.ABC.Witt.Jet.{0, 0} p (ec73929_6895_1_1553 B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ZMod p) (ZMod.commRing p) ec_h0 (ec73929_6895_1_1595 B K H a p ec_h0 x) (ec73929_6895_1_1574 B K H a p) (ec73929_6895_1_1582 B K H a p ec_h0 (ec73929_6895_1_1577 B K H a p ec_h0 (ec73929_6895_1_1602 B K H a p ec_h0 (M i) (Y i))) (ec73929_6895_1_1636 B K H a p ec_h0 g x₀ ne I M Y Z hM hY hZ y i)) (ec73929_6895_1_1607 B K H a p ec_h0 (ec73929_6895_1_1652 B K H a p ec_h0 g x₀ ne I M Y Z hM hY hZ y i))))) (ec73929_6895_1_1651 B K H a p ec_h0 g x₀ ne I M Y Z hM hY hZ y i))

omit g [Fact p.Prime] in
theorem ec73929_6895_1_1672 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (x₀ : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) (ne : @Ne.{1} (ZMod p) (@Int.cast.{0} (ZMod p) (@AddGroupWithOne.toIntCast.{0} (ZMod p) (@Ring.toAddGroupWithOne.{0} (ZMod p) (@DivisionRing.toRing.{0} (ZMod p) (@Field.toDivisionRing.{0} (ZMod p) (@ZMod.instField p ec_h0))))) (x₀ (@Option.none.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))))) (@OfNat.ofNat.{0} (ZMod p) (nat_lit 0) (@Zero.toOfNat0.{0} (ZMod p) (@MulZeroClass.toZero.{0} (ZMod p) (@instMulZeroClassOfSemiring.{0} (ZMod p) (@CommSemiring.toSemiring.{0} (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0))))))))) (I : Type) (fin : Fintype.{0} I) (W' : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0)) (M : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) (Y : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) (Z : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_733 B K H a) (ZMod p) (ec73929_6895_1_726 p ec_h0)), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_941 B K H a))) (ZMod p) (ec73929_6895_1_932 p ec_h0) (@ec73929_6895_1_940 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_957 B K H a p)) W' → ∀ (hM : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1046 B K H a))) (ZMod p) (ec73929_6895_1_1036 p ec_h0) (@ec73929_6895_1_1047 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_1063 B K H a p)) (M i)) (hY : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1147 B K H a))) (ZMod p) (ec73929_6895_1_1142 p ec_h0) (@ec73929_6895_1_1151 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_1168 B K H a p)) (Y i)) (hZ : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1257 B K H a))) (ZMod p) (ec73929_6895_1_1239 p ec_h0) (@ec73929_6895_1_1254 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_1258 B K H a p)) (Z i)) (y : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1459 B K H a))) (ZMod p) (ec73929_6895_1_1441 p ec_h0) (@OAI.NumberTheory.ABC.Witt.scaledWt.{0} (ec73929_6895_1_1459 B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p (ec73929_6895_1_1457 B K H a)) (ec73929_6895_1_49 (ec73929_6895_1_50 (ec73929_6895_1_1457 B K H a (ec73929_6895_1_63 B K H a)) (ec73929_6895_1_83 B)) (ec73929_6895_1_1367 B K H a p)) (Y i)), @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_6895_1_1553 B K H a) p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_1543 B K) (ec73929_6895_1_86 B) (@HAdd.hAdd.{0, 0, 0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_1553 B K H a) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_1553 B K H a) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_1553 B K H a) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@instHAdd.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_1553 B K H a) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@Distrib.toAdd.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_1553 B K H a) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@instDistribOfSemiring.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_1553 B K H a) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@AddMonoidAlgebra.semiring.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_1553 B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@Finsupp.instAddMonoid.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_1553 B K H a))) Nat Nat.instAddMonoid))))) (ec73929_6895_1_1622 B K H a p ec_h0 W') (ec73929_6895_1_1655 B K H a p ec_h0 g x₀ ne I fin M Y Z hM hY hZ y)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (x₀ : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) (ne : @Ne.{1} (ZMod p) (@Int.cast.{0} (ZMod p) (@AddGroupWithOne.toIntCast.{0} (ZMod p) (@Ring.toAddGroupWithOne.{0} (ZMod p) (@DivisionRing.toRing.{0} (ZMod p) (@Field.toDivisionRing.{0} (ZMod p) (@ZMod.instField p ec_h0))))) (x₀ (@Option.none.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))))) (@OfNat.ofNat.{0} (ZMod p) (nat_lit 0) (@Zero.toOfNat0.{0} (ZMod p) (@MulZeroClass.toZero.{0} (ZMod p) (@instMulZeroClassOfSemiring.{0} (ZMod p) (@CommSemiring.toSemiring.{0} (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0))))))))) (I : Type) (fin : Fintype.{0} I) (W' : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0)) (M : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) (Y : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) (Z : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_733 B K H a) (ZMod p) (ec73929_6895_1_726 p ec_h0)) (hW : @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_941 B K H a))) (ZMod p) (ec73929_6895_1_932 p ec_h0) (@ec73929_6895_1_940 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_957 B K H a p)) W') (hM : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1046 B K H a))) (ZMod p) (ec73929_6895_1_1036 p ec_h0) (@ec73929_6895_1_1047 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_1063 B K H a p)) (M i)) (hY : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1147 B K H a))) (ZMod p) (ec73929_6895_1_1142 p ec_h0) (@ec73929_6895_1_1151 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_1168 B K H a p)) (Y i)) (hZ : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1257 B K H a))) (ZMod p) (ec73929_6895_1_1239 p ec_h0) (@ec73929_6895_1_1254 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_1258 B K H a p)) (Z i)) (y : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1459 B K H a))) (ZMod p) (ec73929_6895_1_1441 p ec_h0) (@OAI.NumberTheory.ABC.Witt.scaledWt.{0} (ec73929_6895_1_1459 B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p (ec73929_6895_1_1457 B K H a)) (ec73929_6895_1_49 (ec73929_6895_1_50 (ec73929_6895_1_1457 B K H a (ec73929_6895_1_63 B K H a)) (ec73929_6895_1_83 B)) (ec73929_6895_1_1367 B K H a p)) (Y i)) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds.add (ec73929_6895_1_1553 B K H a) p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_1543 B K) (ec73929_6895_1_86 B) (ec73929_6895_1_1622 B K H a p ec_h0 W') (ec73929_6895_1_1655 B K H a p ec_h0 g x₀ ne I fin M Y Z hM hY hZ y) (@ec73929_6895_1_1560 B K H a p (ec73929_6895_1_57 (ec73929_6895_1_1543 B K) ec73929_6895_1_98) (ec73929_6895_1_149 B) (ec73929_6895_1_1543 B K) (ec73929_6895_1_86 B) (ec73929_6895_1_1622 B K H a p ec_h0 W') (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.rough B K H a p ec_h0 g W' hW) (@ec73929_6895_1_132 (ec73929_6895_1_1543 B K) Real.instIsStrictOrderedRing (@ec73929_6895_1_64 (ec73929_6895_1_1543 B K) (@mul_pos.{0} Real ec73929_6895_1_26 (ec73929_6895_1_86 B) K ec73929_6895_1_24 ec73929_6895_1_38 (ec73929_6895_1_124 B K H g) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale.Kpos B K H g)))) (ec73929_6895_1_1556 B K H g)) (@ec73929_6895_1_1575 B K H a p (ec73929_6895_1_1543 B K) (ec73929_6895_1_86 B) I fin (ec73929_6895_1_1652 B K H a p ec_h0 g x₀ ne I M Y Z hM hY hZ y) fun (i : I) ↦ @And.left (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_6895_1_1668 B K H a) p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_1543 B K) (ec73929_6895_1_86 B) (ec73929_6895_1_1671 B K H a p ec_h0 g x₀ ne I M Y Z hM hY hZ y i)) (And (@Eq.{1} (ZMod p) (ec73929_6895_1_1614 B K H a p ec_h0 x₀ (ec73929_6895_1_1670 B K H a p ec_h0 g x₀ ne I M Y Z hM hY hZ y i)) (ec73929_6895_1_1549 p ec_h0)) (∀ (x : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int), @OAI.NumberTheory.ABC.Witt.Jet.{0, 0} p (ec73929_6895_1_1668 B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ZMod p) (ZMod.commRing p) ec_h0 (ec73929_6895_1_1579 B K H a p ec_h0 (ec73929_6895_1_1559 B K H a x)) (ec73929_6895_1_1669 B K H a p) (Y i) (ec73929_6895_1_1606 B K H a p ec_h0 (Z i)) → @OAI.NumberTheory.ABC.Witt.Jet.{0, 0} p (ec73929_6895_1_1668 B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ZMod p) (ZMod.commRing p) ec_h0 (ec73929_6895_1_1595 B K H a p ec_h0 x) (ec73929_6895_1_1669 B K H a p) (ec73929_6895_1_1582 B K H a p ec_h0 (ec73929_6895_1_1577 B K H a p ec_h0 (ec73929_6895_1_1602 B K H a p ec_h0 (M i) (Y i))) (ec73929_6895_1_1670 B K H a p ec_h0 g x₀ ne I M Y Z hM hY hZ y i)) (ec73929_6895_1_1607 B K H a p ec_h0 (ec73929_6895_1_1671 B K H a p ec_h0 g x₀ ne I M Y Z hM hY hZ y i)))) (@And.right (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_6895_1_1668 B K H a) p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_1555 B K H a) (ec73929_6895_1_86 B) (ec73929_6895_1_1670 B K H a p ec_h0 g x₀ ne I M Y Z hM hY hZ y i)) (And (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_6895_1_1668 B K H a) p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_1543 B K) (ec73929_6895_1_86 B) (ec73929_6895_1_1671 B K H a p ec_h0 g x₀ ne I M Y Z hM hY hZ y i)) (And (@Eq.{1} (ZMod p) (ec73929_6895_1_1614 B K H a p ec_h0 x₀ (ec73929_6895_1_1670 B K H a p ec_h0 g x₀ ne I M Y Z hM hY hZ y i)) (ec73929_6895_1_1549 p ec_h0)) (∀ (x : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int), @OAI.NumberTheory.ABC.Witt.Jet.{0, 0} p (ec73929_6895_1_1668 B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ZMod p) (ZMod.commRing p) ec_h0 (ec73929_6895_1_1579 B K H a p ec_h0 (ec73929_6895_1_1559 B K H a x)) (ec73929_6895_1_1669 B K H a p) (Y i) (ec73929_6895_1_1606 B K H a p ec_h0 (Z i)) → @OAI.NumberTheory.ABC.Witt.Jet.{0, 0} p (ec73929_6895_1_1668 B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ZMod p) (ZMod.commRing p) ec_h0 (ec73929_6895_1_1595 B K H a p ec_h0 x) (ec73929_6895_1_1669 B K H a p) (ec73929_6895_1_1582 B K H a p ec_h0 (ec73929_6895_1_1577 B K H a p ec_h0 (ec73929_6895_1_1602 B K H a p ec_h0 (M i) (Y i))) (ec73929_6895_1_1670 B K H a p ec_h0 g x₀ ne I M Y Z hM hY hZ y i)) (ec73929_6895_1_1607 B K H a p ec_h0 (ec73929_6895_1_1671 B K H a p ec_h0 g x₀ ne I M Y Z hM hY hZ y i))))) (ec73929_6895_1_1651 B K H a p ec_h0 g x₀ ne I M Y Z hM hY hZ y i)))

omit g [Fact p.Prime] in
theorem ec73929_6895_1_1673 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (x₀ : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) (ne : @Ne.{1} (ZMod p) (@Int.cast.{0} (ZMod p) (@AddGroupWithOne.toIntCast.{0} (ZMod p) (@Ring.toAddGroupWithOne.{0} (ZMod p) (@DivisionRing.toRing.{0} (ZMod p) (@Field.toDivisionRing.{0} (ZMod p) (@ZMod.instField p ec_h0))))) (x₀ (@Option.none.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))))) (@OfNat.ofNat.{0} (ZMod p) (nat_lit 0) (@Zero.toOfNat0.{0} (ZMod p) (@MulZeroClass.toZero.{0} (ZMod p) (@instMulZeroClassOfSemiring.{0} (ZMod p) (@CommSemiring.toSemiring.{0} (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0))))))))) (F : Finset.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int)) (I : Type) (fin : Fintype.{0} I) (V : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0)) (W' : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0)) (M : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) (Y : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) (Z : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_733 B K H a) (ZMod p) (ec73929_6895_1_726 p ec_h0)), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_843 B K H a))) (ZMod p) (ec73929_6895_1_830 p ec_h0) (@ec73929_6895_1_836 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_855 B K H a p)) V → ∀ (hM : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1046 B K H a))) (ZMod p) (ec73929_6895_1_1036 p ec_h0) (@ec73929_6895_1_1047 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_1063 B K H a p)) (M i)) (hY : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1147 B K H a))) (ZMod p) (ec73929_6895_1_1142 p ec_h0) (@ec73929_6895_1_1151 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_1168 B K H a p)) (Y i)) (hZ : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1257 B K H a))) (ZMod p) (ec73929_6895_1_1239 p ec_h0) (@ec73929_6895_1_1254 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_1258 B K H a p)) (Z i)), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1352 B K H a))) (ZMod p) (ec73929_6895_1_1345 p ec_h0) (@OAI.NumberTheory.ABC.Witt.scaledWt.{0} (ec73929_6895_1_1352 B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p (ec73929_6895_1_1353 B K H a)) (ec73929_6895_1_49 (ec73929_6895_1_1354 B K H a) (ec73929_6895_1_1367 B K H a p)) V → ∀ (y : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1459 B K H a))) (ZMod p) (ec73929_6895_1_1441 p ec_h0) (@OAI.NumberTheory.ABC.Witt.scaledWt.{0} (ec73929_6895_1_1459 B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p (ec73929_6895_1_1457 B K H a)) (ec73929_6895_1_49 (ec73929_6895_1_50 (ec73929_6895_1_1457 B K H a (ec73929_6895_1_63 B K H a)) (ec73929_6895_1_83 B)) (ec73929_6895_1_1367 B K H a p)) (Y i)), And (@OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_1553 B K H a))) (ZMod p) (ec73929_6895_1_1544 p ec_h0) (@ec73929_6895_1_1254 B K H a (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) p) (ec73929_6895_1_49 (ec73929_6895_1_1543 B K) (ec73929_6895_1_1562 B K H a p)) (ec73929_6895_1_1657 B K H a p ec_h0 g x₀ ne I fin W' M Y Z hM hY hZ y)) (And (@OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_1553 B K H a))) (ZMod p) (ec73929_6895_1_1544 p ec_h0) (@OAI.NumberTheory.ABC.Witt.energy.{0} (ec73929_6895_1_1553 B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) p) (ec73929_6895_1_121 B (ec73929_6895_1_1562 B K H a p)) (ec73929_6895_1_1657 B K H a p ec_h0 g x₀ ne I fin W' M Y Z hM hY hZ y)) (And (@Ne.{1} (ZMod p) (ec73929_6895_1_211 B K H a p (ec73929_6895_1_127 B K H a p fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) ↦ ec73929_6895_1_1583 B K H a p ec_h0 (x₀ i)) (ec73929_6895_1_1641 B K H a p ec_h0 g x₀ ne I fin V M Y Z hM hY hZ y)) (ec73929_6895_1_1549 p ec_h0)) (∀ (z : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int), @Membership.mem.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) (Finset.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int)) (@SetLike.instMembership.{0, 0} (Finset.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int)) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) (@Finset.instSetLike.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int))) F z → @OAI.NumberTheory.ABC.Witt.Jet.{0, 0} p (ec73929_6895_1_1553 B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ZMod p) (ZMod.commRing p) ec_h0 (fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) ↦ ec73929_6895_1_1583 B K H a p ec_h0 (z i)) (ec73929_6895_1_1567 B K H a p) (ec73929_6895_1_1641 B K H a p ec_h0 g x₀ ne I fin V M Y Z hM hY hZ y) (ec73929_6895_1_1658 B K H a p ec_h0 g x₀ ne I fin W' M Y Z hM hY hZ y)))) → And (@OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_1553 B K H a))) (ZMod p) (ec73929_6895_1_1544 p ec_h0) (@OAI.NumberTheory.ABC.Witt.energy.{0} (ec73929_6895_1_1553 B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) p) (ec73929_6895_1_121 B (ec73929_6895_1_1562 B K H a p)) (ec73929_6895_1_1641 B K H a p ec_h0 g x₀ ne I fin V M Y Z hM hY hZ y)) (And (@OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_1553 B K H a))) (ZMod p) (ec73929_6895_1_1544 p ec_h0) (@ec73929_6895_1_1254 B K H a (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) p) (ec73929_6895_1_49 (ec73929_6895_1_1543 B K) (ec73929_6895_1_1562 B K H a p)) (ec73929_6895_1_1657 B K H a p ec_h0 g x₀ ne I fin W' M Y Z hM hY hZ y)) (And (@OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_1553 B K H a))) (ZMod p) (ec73929_6895_1_1544 p ec_h0) (@OAI.NumberTheory.ABC.Witt.energy.{0} (ec73929_6895_1_1553 B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) p) (ec73929_6895_1_121 B (ec73929_6895_1_1562 B K H a p)) (ec73929_6895_1_1657 B K H a p ec_h0 g x₀ ne I fin W' M Y Z hM hY hZ y)) (And (@Ne.{1} (ZMod p) (ec73929_6895_1_211 B K H a p (ec73929_6895_1_127 B K H a p fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) ↦ ec73929_6895_1_1583 B K H a p ec_h0 (x₀ i)) (ec73929_6895_1_1641 B K H a p ec_h0 g x₀ ne I fin V M Y Z hM hY hZ y)) (ec73929_6895_1_1549 p ec_h0)) (∀ (z : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int), @Membership.mem.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) (Finset.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int)) (@SetLike.instMembership.{0, 0} (Finset.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int)) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) (@Finset.instSetLike.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int))) F z → @OAI.NumberTheory.ABC.Witt.Jet.{0, 0} p (ec73929_6895_1_1553 B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ZMod p) (ZMod.commRing p) ec_h0 (fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) ↦ ec73929_6895_1_1583 B K H a p ec_h0 (z i)) (ec73929_6895_1_1567 B K H a p) (ec73929_6895_1_1641 B K H a p ec_h0 g x₀ ne I fin V M Y Z hM hY hZ y) (ec73929_6895_1_1658 B K H a p ec_h0 g x₀ ne I fin W' M Y Z hM hY hZ y))))) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (x₀ : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) (ne : @Ne.{1} (ZMod p) (@Int.cast.{0} (ZMod p) (@AddGroupWithOne.toIntCast.{0} (ZMod p) (@Ring.toAddGroupWithOne.{0} (ZMod p) (@DivisionRing.toRing.{0} (ZMod p) (@Field.toDivisionRing.{0} (ZMod p) (@ZMod.instField p ec_h0))))) (x₀ (@Option.none.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))))) (@OfNat.ofNat.{0} (ZMod p) (nat_lit 0) (@Zero.toOfNat0.{0} (ZMod p) (@MulZeroClass.toZero.{0} (ZMod p) (@instMulZeroClassOfSemiring.{0} (ZMod p) (@CommSemiring.toSemiring.{0} (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0))))))))) (F : Finset.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int)) (I : Type) (fin : Fintype.{0} I) (V : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0)) (W' : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0)) (M : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) (Y : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) (Z : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_733 B K H a) (ZMod p) (ec73929_6895_1_726 p ec_h0)) (hV : @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_843 B K H a))) (ZMod p) (ec73929_6895_1_830 p ec_h0) (@ec73929_6895_1_836 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_855 B K H a p)) V) (hM : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1046 B K H a))) (ZMod p) (ec73929_6895_1_1036 p ec_h0) (@ec73929_6895_1_1047 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_1063 B K H a p)) (M i)) (hY : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1147 B K H a))) (ZMod p) (ec73929_6895_1_1142 p ec_h0) (@ec73929_6895_1_1151 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_1168 B K H a p)) (Y i)) (hZ : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1257 B K H a))) (ZMod p) (ec73929_6895_1_1239 p ec_h0) (@ec73929_6895_1_1254 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_1258 B K H a p)) (Z i)) (v : @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1352 B K H a))) (ZMod p) (ec73929_6895_1_1345 p ec_h0) (@OAI.NumberTheory.ABC.Witt.scaledWt.{0} (ec73929_6895_1_1352 B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p (ec73929_6895_1_1353 B K H a)) (ec73929_6895_1_49 (ec73929_6895_1_1354 B K H a) (ec73929_6895_1_1367 B K H a p)) V) (y : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1459 B K H a))) (ZMod p) (ec73929_6895_1_1441 p ec_h0) (@OAI.NumberTheory.ABC.Witt.scaledWt.{0} (ec73929_6895_1_1459 B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p (ec73929_6895_1_1457 B K H a)) (ec73929_6895_1_49 (ec73929_6895_1_50 (ec73929_6895_1_1457 B K H a (ec73929_6895_1_63 B K H a)) (ec73929_6895_1_83 B)) (ec73929_6895_1_1367 B K H a p)) (Y i)) ↦ @And.intro (@OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_1553 B K H a))) (ZMod p) (ec73929_6895_1_1544 p ec_h0) (@OAI.NumberTheory.ABC.Witt.energy.{0} (ec73929_6895_1_1553 B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) p) (ec73929_6895_1_121 B (ec73929_6895_1_1562 B K H a p)) (ec73929_6895_1_1641 B K H a p ec_h0 g x₀ ne I fin V M Y Z hM hY hZ y)) (And (@OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_1553 B K H a))) (ZMod p) (ec73929_6895_1_1544 p ec_h0) (@ec73929_6895_1_1254 B K H a (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) p) (ec73929_6895_1_49 (ec73929_6895_1_1543 B K) (ec73929_6895_1_1562 B K H a p)) (ec73929_6895_1_1657 B K H a p ec_h0 g x₀ ne I fin W' M Y Z hM hY hZ y)) (And (@OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_1553 B K H a))) (ZMod p) (ec73929_6895_1_1544 p ec_h0) (@OAI.NumberTheory.ABC.Witt.energy.{0} (ec73929_6895_1_1553 B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) p) (ec73929_6895_1_121 B (ec73929_6895_1_1562 B K H a p)) (ec73929_6895_1_1657 B K H a p ec_h0 g x₀ ne I fin W' M Y Z hM hY hZ y)) (And (@Ne.{1} (ZMod p) (ec73929_6895_1_211 B K H a p (ec73929_6895_1_127 B K H a p fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) ↦ ec73929_6895_1_1583 B K H a p ec_h0 (x₀ i)) (ec73929_6895_1_1641 B K H a p ec_h0 g x₀ ne I fin V M Y Z hM hY hZ y)) (ec73929_6895_1_1549 p ec_h0)) (∀ (z : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int), @Membership.mem.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) (Finset.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int)) (@SetLike.instMembership.{0, 0} (Finset.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int)) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) (@Finset.instSetLike.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int))) F z → @OAI.NumberTheory.ABC.Witt.Jet.{0, 0} p (ec73929_6895_1_1553 B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ZMod p) (ZMod.commRing p) ec_h0 (fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) ↦ ec73929_6895_1_1583 B K H a p ec_h0 (z i)) (ec73929_6895_1_1567 B K H a p) (ec73929_6895_1_1641 B K H a p ec_h0 g x₀ ne I fin V M Y Z hM hY hZ y) (ec73929_6895_1_1658 B K H a p ec_h0 g x₀ ne I fin W' M Y Z hM hY hZ y))))) (@ec73929_6895_1_1573 B K H a p (ec73929_6895_1_1555 B K H a) (ec73929_6895_1_86 B) (ec73929_6895_1_1641 B K H a p ec_h0 g x₀ ne I fin V M Y Z hM hY hZ y) (ec73929_6895_1_1661 B K H a p ec_h0 g x₀ ne I fin V M Y Z hV hM hY hZ v y))

omit g [Fact p.Prime] in
theorem ec73929_6895_1_1674 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (x₀ : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) (ne : @Ne.{1} (ZMod p) (@Int.cast.{0} (ZMod p) (@AddGroupWithOne.toIntCast.{0} (ZMod p) (@Ring.toAddGroupWithOne.{0} (ZMod p) (@DivisionRing.toRing.{0} (ZMod p) (@Field.toDivisionRing.{0} (ZMod p) (@ZMod.instField p ec_h0))))) (x₀ (@Option.none.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))))) (@OfNat.ofNat.{0} (ZMod p) (nat_lit 0) (@Zero.toOfNat0.{0} (ZMod p) (@MulZeroClass.toZero.{0} (ZMod p) (@instMulZeroClassOfSemiring.{0} (ZMod p) (@CommSemiring.toSemiring.{0} (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0))))))))) (F : Finset.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int)) (I : Type) (fin : Fintype.{0} I) (V : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0)) (W' : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0)) (M : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) (Y : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) (Z : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_733 B K H a) (ZMod p) (ec73929_6895_1_726 p ec_h0)), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_843 B K H a))) (ZMod p) (ec73929_6895_1_830 p ec_h0) (@ec73929_6895_1_836 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_855 B K H a p)) V → ∀ (hM : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1046 B K H a))) (ZMod p) (ec73929_6895_1_1036 p ec_h0) (@ec73929_6895_1_1047 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_1063 B K H a p)) (M i)) (hY : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1147 B K H a))) (ZMod p) (ec73929_6895_1_1142 p ec_h0) (@ec73929_6895_1_1151 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_1168 B K H a p)) (Y i)) (hZ : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1257 B K H a))) (ZMod p) (ec73929_6895_1_1239 p ec_h0) (@ec73929_6895_1_1254 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_1258 B K H a p)) (Z i)), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1352 B K H a))) (ZMod p) (ec73929_6895_1_1345 p ec_h0) (@OAI.NumberTheory.ABC.Witt.scaledWt.{0} (ec73929_6895_1_1352 B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p (ec73929_6895_1_1353 B K H a)) (ec73929_6895_1_49 (ec73929_6895_1_1354 B K H a) (ec73929_6895_1_1367 B K H a p)) V → ∀ (y : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1459 B K H a))) (ZMod p) (ec73929_6895_1_1441 p ec_h0) (@OAI.NumberTheory.ABC.Witt.scaledWt.{0} (ec73929_6895_1_1459 B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p (ec73929_6895_1_1457 B K H a)) (ec73929_6895_1_49 (ec73929_6895_1_50 (ec73929_6895_1_1457 B K H a (ec73929_6895_1_63 B K H a)) (ec73929_6895_1_83 B)) (ec73929_6895_1_1367 B K H a p)) (Y i)), And (@OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_1553 B K H a))) (ZMod p) (ec73929_6895_1_1544 p ec_h0) (@OAI.NumberTheory.ABC.Witt.energy.{0} (ec73929_6895_1_1553 B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) p) (ec73929_6895_1_121 B (ec73929_6895_1_1562 B K H a p)) (ec73929_6895_1_1641 B K H a p ec_h0 g x₀ ne I fin V M Y Z hM hY hZ y)) (And (@OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_1553 B K H a))) (ZMod p) (ec73929_6895_1_1544 p ec_h0) (@ec73929_6895_1_1254 B K H a (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) p) (ec73929_6895_1_49 (ec73929_6895_1_1543 B K) (ec73929_6895_1_1562 B K H a p)) (ec73929_6895_1_1657 B K H a p ec_h0 g x₀ ne I fin W' M Y Z hM hY hZ y)) (And (@OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_1553 B K H a))) (ZMod p) (ec73929_6895_1_1544 p ec_h0) (@OAI.NumberTheory.ABC.Witt.energy.{0} (ec73929_6895_1_1553 B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) p) (ec73929_6895_1_121 B (ec73929_6895_1_1562 B K H a p)) (ec73929_6895_1_1657 B K H a p ec_h0 g x₀ ne I fin W' M Y Z hM hY hZ y)) (And (@Ne.{1} (ZMod p) (ec73929_6895_1_211 B K H a p (ec73929_6895_1_127 B K H a p fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) ↦ ec73929_6895_1_1583 B K H a p ec_h0 (x₀ i)) (ec73929_6895_1_1641 B K H a p ec_h0 g x₀ ne I fin V M Y Z hM hY hZ y)) (ec73929_6895_1_1549 p ec_h0)) (∀ (z : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int), @Membership.mem.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) (Finset.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int)) (@SetLike.instMembership.{0, 0} (Finset.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int)) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) (@Finset.instSetLike.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int))) F z → @OAI.NumberTheory.ABC.Witt.Jet.{0, 0} p (ec73929_6895_1_1553 B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ZMod p) (ZMod.commRing p) ec_h0 (fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) ↦ ec73929_6895_1_1583 B K H a p ec_h0 (z i)) (ec73929_6895_1_1567 B K H a p) (ec73929_6895_1_1641 B K H a p ec_h0 g x₀ ne I fin V M Y Z hM hY hZ y) (ec73929_6895_1_1658 B K H a p ec_h0 g x₀ ne I fin W' M Y Z hM hY hZ y))))) → And (@OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_1553 B K H a))) (ZMod p) (ec73929_6895_1_1544 p ec_h0) (@ec73929_6895_1_1254 B K H a (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) p) (ec73929_6895_1_49 (ec73929_6895_1_1555 B K H a) (ec73929_6895_1_1562 B K H a p)) (ec73929_6895_1_1641 B K H a p ec_h0 g x₀ ne I fin V M Y Z hM hY hZ y)) (And (@OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_1553 B K H a))) (ZMod p) (ec73929_6895_1_1544 p ec_h0) (@OAI.NumberTheory.ABC.Witt.energy.{0} (ec73929_6895_1_1553 B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) p) (ec73929_6895_1_121 B (ec73929_6895_1_1562 B K H a p)) (ec73929_6895_1_1641 B K H a p ec_h0 g x₀ ne I fin V M Y Z hM hY hZ y)) (And (@OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_1553 B K H a))) (ZMod p) (ec73929_6895_1_1544 p ec_h0) (@ec73929_6895_1_1254 B K H a (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) p) (ec73929_6895_1_49 (ec73929_6895_1_1543 B K) (ec73929_6895_1_1562 B K H a p)) (ec73929_6895_1_1657 B K H a p ec_h0 g x₀ ne I fin W' M Y Z hM hY hZ y)) (And (@OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_1553 B K H a))) (ZMod p) (ec73929_6895_1_1544 p ec_h0) (@OAI.NumberTheory.ABC.Witt.energy.{0} (ec73929_6895_1_1553 B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) p) (ec73929_6895_1_121 B (ec73929_6895_1_1562 B K H a p)) (ec73929_6895_1_1657 B K H a p ec_h0 g x₀ ne I fin W' M Y Z hM hY hZ y)) (And (@Ne.{1} (ZMod p) (ec73929_6895_1_211 B K H a p (ec73929_6895_1_127 B K H a p fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) ↦ ec73929_6895_1_1583 B K H a p ec_h0 (x₀ i)) (ec73929_6895_1_1641 B K H a p ec_h0 g x₀ ne I fin V M Y Z hM hY hZ y)) (ec73929_6895_1_1549 p ec_h0)) (∀ (z : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int), @Membership.mem.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) (Finset.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int)) (@SetLike.instMembership.{0, 0} (Finset.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int)) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) (@Finset.instSetLike.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int))) F z → @OAI.NumberTheory.ABC.Witt.Jet.{0, 0} p (ec73929_6895_1_1553 B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ZMod p) (ZMod.commRing p) ec_h0 (fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) ↦ ec73929_6895_1_1583 B K H a p ec_h0 (z i)) (ec73929_6895_1_1567 B K H a p) (ec73929_6895_1_1641 B K H a p ec_h0 g x₀ ne I fin V M Y Z hM hY hZ y) (ec73929_6895_1_1658 B K H a p ec_h0 g x₀ ne I fin W' M Y Z hM hY hZ y)))))) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (x₀ : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) (ne : @Ne.{1} (ZMod p) (@Int.cast.{0} (ZMod p) (@AddGroupWithOne.toIntCast.{0} (ZMod p) (@Ring.toAddGroupWithOne.{0} (ZMod p) (@DivisionRing.toRing.{0} (ZMod p) (@Field.toDivisionRing.{0} (ZMod p) (@ZMod.instField p ec_h0))))) (x₀ (@Option.none.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))))) (@OfNat.ofNat.{0} (ZMod p) (nat_lit 0) (@Zero.toOfNat0.{0} (ZMod p) (@MulZeroClass.toZero.{0} (ZMod p) (@instMulZeroClassOfSemiring.{0} (ZMod p) (@CommSemiring.toSemiring.{0} (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0))))))))) (F : Finset.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int)) (I : Type) (fin : Fintype.{0} I) (V : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0)) (W' : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0)) (M : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) (Y : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) (Z : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_733 B K H a) (ZMod p) (ec73929_6895_1_726 p ec_h0)) (hV : @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_843 B K H a))) (ZMod p) (ec73929_6895_1_830 p ec_h0) (@ec73929_6895_1_836 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_855 B K H a p)) V) (hM : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1046 B K H a))) (ZMod p) (ec73929_6895_1_1036 p ec_h0) (@ec73929_6895_1_1047 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_1063 B K H a p)) (M i)) (hY : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1147 B K H a))) (ZMod p) (ec73929_6895_1_1142 p ec_h0) (@ec73929_6895_1_1151 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_1168 B K H a p)) (Y i)) (hZ : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1257 B K H a))) (ZMod p) (ec73929_6895_1_1239 p ec_h0) (@ec73929_6895_1_1254 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_1258 B K H a p)) (Z i)) (v : @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1352 B K H a))) (ZMod p) (ec73929_6895_1_1345 p ec_h0) (@OAI.NumberTheory.ABC.Witt.scaledWt.{0} (ec73929_6895_1_1352 B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p (ec73929_6895_1_1353 B K H a)) (ec73929_6895_1_49 (ec73929_6895_1_1354 B K H a) (ec73929_6895_1_1367 B K H a p)) V) (y : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1459 B K H a))) (ZMod p) (ec73929_6895_1_1441 p ec_h0) (@OAI.NumberTheory.ABC.Witt.scaledWt.{0} (ec73929_6895_1_1459 B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p (ec73929_6895_1_1457 B K H a)) (ec73929_6895_1_49 (ec73929_6895_1_50 (ec73929_6895_1_1457 B K H a (ec73929_6895_1_63 B K H a)) (ec73929_6895_1_83 B)) (ec73929_6895_1_1367 B K H a p)) (Y i)) ↦ @And.intro (@OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_1553 B K H a))) (ZMod p) (ec73929_6895_1_1544 p ec_h0) (@ec73929_6895_1_1254 B K H a (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) p) (ec73929_6895_1_49 (ec73929_6895_1_1555 B K H a) (ec73929_6895_1_1562 B K H a p)) (ec73929_6895_1_1641 B K H a p ec_h0 g x₀ ne I fin V M Y Z hM hY hZ y)) (And (@OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_1553 B K H a))) (ZMod p) (ec73929_6895_1_1544 p ec_h0) (@OAI.NumberTheory.ABC.Witt.energy.{0} (ec73929_6895_1_1553 B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) p) (ec73929_6895_1_121 B (ec73929_6895_1_1562 B K H a p)) (ec73929_6895_1_1641 B K H a p ec_h0 g x₀ ne I fin V M Y Z hM hY hZ y)) (And (@OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_1553 B K H a))) (ZMod p) (ec73929_6895_1_1544 p ec_h0) (@ec73929_6895_1_1254 B K H a (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) p) (ec73929_6895_1_49 (ec73929_6895_1_1543 B K) (ec73929_6895_1_1562 B K H a p)) (ec73929_6895_1_1657 B K H a p ec_h0 g x₀ ne I fin W' M Y Z hM hY hZ y)) (And (@OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_1553 B K H a))) (ZMod p) (ec73929_6895_1_1544 p ec_h0) (@OAI.NumberTheory.ABC.Witt.energy.{0} (ec73929_6895_1_1553 B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) p) (ec73929_6895_1_121 B (ec73929_6895_1_1562 B K H a p)) (ec73929_6895_1_1657 B K H a p ec_h0 g x₀ ne I fin W' M Y Z hM hY hZ y)) (And (@Ne.{1} (ZMod p) (ec73929_6895_1_211 B K H a p (ec73929_6895_1_127 B K H a p fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) ↦ ec73929_6895_1_1583 B K H a p ec_h0 (x₀ i)) (ec73929_6895_1_1641 B K H a p ec_h0 g x₀ ne I fin V M Y Z hM hY hZ y)) (ec73929_6895_1_1549 p ec_h0)) (∀ (z : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int), @Membership.mem.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) (Finset.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int)) (@SetLike.instMembership.{0, 0} (Finset.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int)) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) (@Finset.instSetLike.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int))) F z → @OAI.NumberTheory.ABC.Witt.Jet.{0, 0} p (ec73929_6895_1_1553 B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ZMod p) (ZMod.commRing p) ec_h0 (fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) ↦ ec73929_6895_1_1583 B K H a p ec_h0 (z i)) (ec73929_6895_1_1567 B K H a p) (ec73929_6895_1_1641 B K H a p ec_h0 g x₀ ne I fin V M Y Z hM hY hZ y) (ec73929_6895_1_1658 B K H a p ec_h0 g x₀ ne I fin W' M Y Z hM hY hZ y)))))) (@ec73929_6895_1_1569 B K H a p (ec73929_6895_1_1555 B K H a) (ec73929_6895_1_86 B) (ec73929_6895_1_1641 B K H a p ec_h0 g x₀ ne I fin V M Y Z hM hY hZ y) (ec73929_6895_1_1661 B K H a p ec_h0 g x₀ ne I fin V M Y Z hV hM hY hZ v y))

omit g [Fact p.Prime] in
theorem ec73929_6895_1_1676 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (x₀ : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) (ne : @Ne.{1} (ZMod p) (@Int.cast.{0} (ZMod p) (@AddGroupWithOne.toIntCast.{0} (ZMod p) (@Ring.toAddGroupWithOne.{0} (ZMod p) (@DivisionRing.toRing.{0} (ZMod p) (@Field.toDivisionRing.{0} (ZMod p) (@ZMod.instField p ec_h0))))) (x₀ (@Option.none.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))))) (@OfNat.ofNat.{0} (ZMod p) (nat_lit 0) (@Zero.toOfNat0.{0} (ZMod p) (@MulZeroClass.toZero.{0} (ZMod p) (@instMulZeroClassOfSemiring.{0} (ZMod p) (@CommSemiring.toSemiring.{0} (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0))))))))) (I : Type) (fin : Fintype.{0} I) (W' : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0)) (M : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) (Y : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) (Z : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_733 B K H a) (ZMod p) (ec73929_6895_1_726 p ec_h0)), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_941 B K H a))) (ZMod p) (ec73929_6895_1_932 p ec_h0) (@ec73929_6895_1_940 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_957 B K H a p)) W' → ∀ (hM : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1046 B K H a))) (ZMod p) (ec73929_6895_1_1036 p ec_h0) (@ec73929_6895_1_1047 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_1063 B K H a p)) (M i)) (hY : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1147 B K H a))) (ZMod p) (ec73929_6895_1_1142 p ec_h0) (@ec73929_6895_1_1151 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_1168 B K H a p)) (Y i)) (hZ : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1257 B K H a))) (ZMod p) (ec73929_6895_1_1239 p ec_h0) (@ec73929_6895_1_1254 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_1258 B K H a p)) (Z i)) (y : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1459 B K H a))) (ZMod p) (ec73929_6895_1_1441 p ec_h0) (@OAI.NumberTheory.ABC.Witt.scaledWt.{0} (ec73929_6895_1_1459 B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p (ec73929_6895_1_1457 B K H a)) (ec73929_6895_1_49 (ec73929_6895_1_50 (ec73929_6895_1_1457 B K H a (ec73929_6895_1_63 B K H a)) (ec73929_6895_1_83 B)) (ec73929_6895_1_1367 B K H a p)) (Y i)), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p)) (@OAI.NumberTheory.ABC.Witt.energy.{0} (ec73929_6895_1_39 B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) p) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec73929_6895_1_86 B) (@Nat.cast.{0} Real Real.instNatCast (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.lastWeight p (ec73929_6895_1_39 B K H a)))) (ec73929_6895_1_1657 B K H a p ec_h0 g x₀ ne I fin W' M Y Z hM hY hZ y) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (x₀ : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) (ne : @Ne.{1} (ZMod p) (@Int.cast.{0} (ZMod p) (@AddGroupWithOne.toIntCast.{0} (ZMod p) (@Ring.toAddGroupWithOne.{0} (ZMod p) (@DivisionRing.toRing.{0} (ZMod p) (@Field.toDivisionRing.{0} (ZMod p) (@ZMod.instField p ec_h0))))) (x₀ (@Option.none.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))))) (@OfNat.ofNat.{0} (ZMod p) (nat_lit 0) (@Zero.toOfNat0.{0} (ZMod p) (@MulZeroClass.toZero.{0} (ZMod p) (@instMulZeroClassOfSemiring.{0} (ZMod p) (@CommSemiring.toSemiring.{0} (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0))))))))) (I : Type) (fin : Fintype.{0} I) (W' : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0)) (M : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) (Y : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) (Z : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_733 B K H a) (ZMod p) (ec73929_6895_1_726 p ec_h0)) (hW : @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_941 B K H a))) (ZMod p) (ec73929_6895_1_932 p ec_h0) (@ec73929_6895_1_940 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_957 B K H a p)) W') (hM : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1046 B K H a))) (ZMod p) (ec73929_6895_1_1036 p ec_h0) (@ec73929_6895_1_1047 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_1063 B K H a p)) (M i)) (hY : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1147 B K H a))) (ZMod p) (ec73929_6895_1_1142 p ec_h0) (@ec73929_6895_1_1151 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_1168 B K H a p)) (Y i)) (hZ : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1257 B K H a))) (ZMod p) (ec73929_6895_1_1239 p ec_h0) (@ec73929_6895_1_1254 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_1258 B K H a p)) (Z i)) (y : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1459 B K H a))) (ZMod p) (ec73929_6895_1_1441 p ec_h0) (@OAI.NumberTheory.ABC.Witt.scaledWt.{0} (ec73929_6895_1_1459 B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p (ec73929_6895_1_1457 B K H a)) (ec73929_6895_1_49 (ec73929_6895_1_50 (ec73929_6895_1_1457 B K H a (ec73929_6895_1_63 B K H a)) (ec73929_6895_1_83 B)) (ec73929_6895_1_1367 B K H a p)) (Y i)) ↦ @ec73929_6895_1_1573 B K H a p (ec73929_6895_1_1543 B K) (ec73929_6895_1_86 B) (ec73929_6895_1_1657 B K H a p ec_h0 g x₀ ne I fin W' M Y Z hM hY hZ y) (ec73929_6895_1_1672 B K H a p ec_h0 g x₀ ne I fin W' M Y Z hW hM hY hZ y)

omit g [Fact p.Prime] in
theorem ec73929_6895_1_1677 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (x₀ : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) (ne : @Ne.{1} (ZMod p) (@Int.cast.{0} (ZMod p) (@AddGroupWithOne.toIntCast.{0} (ZMod p) (@Ring.toAddGroupWithOne.{0} (ZMod p) (@DivisionRing.toRing.{0} (ZMod p) (@Field.toDivisionRing.{0} (ZMod p) (@ZMod.instField p ec_h0))))) (x₀ (@Option.none.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))))) (@OfNat.ofNat.{0} (ZMod p) (nat_lit 0) (@Zero.toOfNat0.{0} (ZMod p) (@MulZeroClass.toZero.{0} (ZMod p) (@instMulZeroClassOfSemiring.{0} (ZMod p) (@CommSemiring.toSemiring.{0} (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0))))))))) (I : Type) (fin : Fintype.{0} I) (W' : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0)) (M : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) (Y : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) (Z : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_733 B K H a) (ZMod p) (ec73929_6895_1_726 p ec_h0)), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_941 B K H a))) (ZMod p) (ec73929_6895_1_932 p ec_h0) (@ec73929_6895_1_940 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_957 B K H a p)) W' → ∀ (hM : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1046 B K H a))) (ZMod p) (ec73929_6895_1_1036 p ec_h0) (@ec73929_6895_1_1047 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_1063 B K H a p)) (M i)) (hY : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1147 B K H a))) (ZMod p) (ec73929_6895_1_1142 p ec_h0) (@ec73929_6895_1_1151 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_1168 B K H a p)) (Y i)) (hZ : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1257 B K H a))) (ZMod p) (ec73929_6895_1_1239 p ec_h0) (@ec73929_6895_1_1254 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_1258 B K H a p)) (Z i)) (y : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1459 B K H a))) (ZMod p) (ec73929_6895_1_1441 p ec_h0) (@OAI.NumberTheory.ABC.Witt.scaledWt.{0} (ec73929_6895_1_1459 B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p (ec73929_6895_1_1457 B K H a)) (ec73929_6895_1_49 (ec73929_6895_1_50 (ec73929_6895_1_1457 B K H a (ec73929_6895_1_63 B K H a)) (ec73929_6895_1_83 B)) (ec73929_6895_1_1367 B K H a p)) (Y i)), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p)) (@OAI.NumberTheory.ABC.Witt.wt.{0} (ec73929_6895_1_39 B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) p) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec73929_6895_1_1543 B K) (@Nat.cast.{0} Real Real.instNatCast (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.lastWeight p (ec73929_6895_1_39 B K H a)))) (ec73929_6895_1_1657 B K H a p ec_h0 g x₀ ne I fin W' M Y Z hM hY hZ y) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (x₀ : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) (ne : @Ne.{1} (ZMod p) (@Int.cast.{0} (ZMod p) (@AddGroupWithOne.toIntCast.{0} (ZMod p) (@Ring.toAddGroupWithOne.{0} (ZMod p) (@DivisionRing.toRing.{0} (ZMod p) (@Field.toDivisionRing.{0} (ZMod p) (@ZMod.instField p ec_h0))))) (x₀ (@Option.none.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))))) (@OfNat.ofNat.{0} (ZMod p) (nat_lit 0) (@Zero.toOfNat0.{0} (ZMod p) (@MulZeroClass.toZero.{0} (ZMod p) (@instMulZeroClassOfSemiring.{0} (ZMod p) (@CommSemiring.toSemiring.{0} (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0))))))))) (I : Type) (fin : Fintype.{0} I) (W' : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0)) (M : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) (Y : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) (Z : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_733 B K H a) (ZMod p) (ec73929_6895_1_726 p ec_h0)) (hW : @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_941 B K H a))) (ZMod p) (ec73929_6895_1_932 p ec_h0) (@ec73929_6895_1_940 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_957 B K H a p)) W') (hM : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1046 B K H a))) (ZMod p) (ec73929_6895_1_1036 p ec_h0) (@ec73929_6895_1_1047 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_1063 B K H a p)) (M i)) (hY : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1147 B K H a))) (ZMod p) (ec73929_6895_1_1142 p ec_h0) (@ec73929_6895_1_1151 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_1168 B K H a p)) (Y i)) (hZ : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1257 B K H a))) (ZMod p) (ec73929_6895_1_1239 p ec_h0) (@ec73929_6895_1_1254 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_1258 B K H a p)) (Z i)) (y : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1459 B K H a))) (ZMod p) (ec73929_6895_1_1441 p ec_h0) (@OAI.NumberTheory.ABC.Witt.scaledWt.{0} (ec73929_6895_1_1459 B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p (ec73929_6895_1_1457 B K H a)) (ec73929_6895_1_49 (ec73929_6895_1_50 (ec73929_6895_1_1457 B K H a (ec73929_6895_1_63 B K H a)) (ec73929_6895_1_83 B)) (ec73929_6895_1_1367 B K H a p)) (Y i)) ↦ @ec73929_6895_1_1569 B K H a p (ec73929_6895_1_1543 B K) (ec73929_6895_1_86 B) (ec73929_6895_1_1657 B K H a p ec_h0 g x₀ ne I fin W' M Y Z hM hY hZ y) (ec73929_6895_1_1672 B K H a p ec_h0 g x₀ ne I fin W' M Y Z hW hM hY hZ y)

omit g [Fact p.Prime] in
theorem ec73929_6895_1_1687 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (x₀ : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) (ne : @Ne.{1} (ZMod p) (@Int.cast.{0} (ZMod p) (@AddGroupWithOne.toIntCast.{0} (ZMod p) (@Ring.toAddGroupWithOne.{0} (ZMod p) (@DivisionRing.toRing.{0} (ZMod p) (@Field.toDivisionRing.{0} (ZMod p) (@ZMod.instField p ec_h0))))) (x₀ (@Option.none.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))))) (@OfNat.ofNat.{0} (ZMod p) (nat_lit 0) (@Zero.toOfNat0.{0} (ZMod p) (@MulZeroClass.toZero.{0} (ZMod p) (@instMulZeroClassOfSemiring.{0} (ZMod p) (@CommSemiring.toSemiring.{0} (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0))))))))) (F : Finset.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int)) (I : Type) (fin : Fintype.{0} I) (V : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0)) (W' : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0)) (M : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) (Y : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) (Z : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_733 B K H a) (ZMod p) (ec73929_6895_1_726 p ec_h0)), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_941 B K H a))) (ZMod p) (ec73929_6895_1_932 p ec_h0) (@ec73929_6895_1_940 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_957 B K H a p)) W' → ∀ (hM : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1046 B K H a))) (ZMod p) (ec73929_6895_1_1036 p ec_h0) (@ec73929_6895_1_1047 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_1063 B K H a p)) (M i)) (hY : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1147 B K H a))) (ZMod p) (ec73929_6895_1_1142 p ec_h0) (@ec73929_6895_1_1151 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_1168 B K H a p)) (Y i)) (hZ : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1257 B K H a))) (ZMod p) (ec73929_6895_1_1239 p ec_h0) (@ec73929_6895_1_1254 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_1258 B K H a p)) (Z i)) (y : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1459 B K H a))) (ZMod p) (ec73929_6895_1_1441 p ec_h0) (@OAI.NumberTheory.ABC.Witt.scaledWt.{0} (ec73929_6895_1_1459 B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p (ec73929_6895_1_1457 B K H a)) (ec73929_6895_1_49 (ec73929_6895_1_50 (ec73929_6895_1_1457 B K H a (ec73929_6895_1_63 B K H a)) (ec73929_6895_1_83 B)) (ec73929_6895_1_1367 B K H a p)) (Y i)), And (@Ne.{1} (ZMod p) (ec73929_6895_1_211 B K H a p (ec73929_6895_1_127 B K H a p fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) ↦ ec73929_6895_1_1583 B K H a p ec_h0 (x₀ i)) (ec73929_6895_1_1641 B K H a p ec_h0 g x₀ ne I fin V M Y Z hM hY hZ y)) (ec73929_6895_1_1549 p ec_h0)) (∀ (z : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int), @Membership.mem.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) (Finset.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int)) (@SetLike.instMembership.{0, 0} (Finset.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int)) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) (@Finset.instSetLike.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int))) F z → @OAI.NumberTheory.ABC.Witt.Jet.{0, 0} p (ec73929_6895_1_1553 B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ZMod p) (ZMod.commRing p) ec_h0 (fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) ↦ ec73929_6895_1_1583 B K H a p ec_h0 (z i)) (ec73929_6895_1_1567 B K H a p) (ec73929_6895_1_1641 B K H a p ec_h0 g x₀ ne I fin V M Y Z hM hY hZ y) (ec73929_6895_1_1658 B K H a p ec_h0 g x₀ ne I fin W' M Y Z hM hY hZ y)) → And (@OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_1553 B K H a))) (ZMod p) (ec73929_6895_1_1544 p ec_h0) (@OAI.NumberTheory.ABC.Witt.energy.{0} (ec73929_6895_1_1553 B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) p) (ec73929_6895_1_121 B (ec73929_6895_1_1562 B K H a p)) (ec73929_6895_1_1657 B K H a p ec_h0 g x₀ ne I fin W' M Y Z hM hY hZ y)) (And (@Ne.{1} (ZMod p) (ec73929_6895_1_211 B K H a p (ec73929_6895_1_127 B K H a p fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) ↦ ec73929_6895_1_1583 B K H a p ec_h0 (x₀ i)) (ec73929_6895_1_1641 B K H a p ec_h0 g x₀ ne I fin V M Y Z hM hY hZ y)) (ec73929_6895_1_1549 p ec_h0)) (∀ (z : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int), @Membership.mem.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) (Finset.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int)) (@SetLike.instMembership.{0, 0} (Finset.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int)) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) (@Finset.instSetLike.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int))) F z → @OAI.NumberTheory.ABC.Witt.Jet.{0, 0} p (ec73929_6895_1_1553 B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ZMod p) (ZMod.commRing p) ec_h0 (fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) ↦ ec73929_6895_1_1583 B K H a p ec_h0 (z i)) (ec73929_6895_1_1567 B K H a p) (ec73929_6895_1_1641 B K H a p ec_h0 g x₀ ne I fin V M Y Z hM hY hZ y) (ec73929_6895_1_1658 B K H a p ec_h0 g x₀ ne I fin W' M Y Z hM hY hZ y))) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (x₀ : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) (ne : @Ne.{1} (ZMod p) (@Int.cast.{0} (ZMod p) (@AddGroupWithOne.toIntCast.{0} (ZMod p) (@Ring.toAddGroupWithOne.{0} (ZMod p) (@DivisionRing.toRing.{0} (ZMod p) (@Field.toDivisionRing.{0} (ZMod p) (@ZMod.instField p ec_h0))))) (x₀ (@Option.none.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))))) (@OfNat.ofNat.{0} (ZMod p) (nat_lit 0) (@Zero.toOfNat0.{0} (ZMod p) (@MulZeroClass.toZero.{0} (ZMod p) (@instMulZeroClassOfSemiring.{0} (ZMod p) (@CommSemiring.toSemiring.{0} (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0))))))))) (F : Finset.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int)) (I : Type) (fin : Fintype.{0} I) (V : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0)) (W' : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0)) (M : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) (Y : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) (Z : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_733 B K H a) (ZMod p) (ec73929_6895_1_726 p ec_h0)) (hW : @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_941 B K H a))) (ZMod p) (ec73929_6895_1_932 p ec_h0) (@ec73929_6895_1_940 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_957 B K H a p)) W') (hM : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1046 B K H a))) (ZMod p) (ec73929_6895_1_1036 p ec_h0) (@ec73929_6895_1_1047 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_1063 B K H a p)) (M i)) (hY : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1147 B K H a))) (ZMod p) (ec73929_6895_1_1142 p ec_h0) (@ec73929_6895_1_1151 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_1168 B K H a p)) (Y i)) (hZ : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1257 B K H a))) (ZMod p) (ec73929_6895_1_1239 p ec_h0) (@ec73929_6895_1_1254 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_1258 B K H a p)) (Z i)) (y : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1459 B K H a))) (ZMod p) (ec73929_6895_1_1441 p ec_h0) (@OAI.NumberTheory.ABC.Witt.scaledWt.{0} (ec73929_6895_1_1459 B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p (ec73929_6895_1_1457 B K H a)) (ec73929_6895_1_49 (ec73929_6895_1_50 (ec73929_6895_1_1457 B K H a (ec73929_6895_1_63 B K H a)) (ec73929_6895_1_83 B)) (ec73929_6895_1_1367 B K H a p)) (Y i)) ↦ @And.intro (@OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_1553 B K H a))) (ZMod p) (ec73929_6895_1_1544 p ec_h0) (@OAI.NumberTheory.ABC.Witt.energy.{0} (ec73929_6895_1_1553 B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) p) (ec73929_6895_1_121 B (ec73929_6895_1_1562 B K H a p)) (ec73929_6895_1_1657 B K H a p ec_h0 g x₀ ne I fin W' M Y Z hM hY hZ y)) (And (@Ne.{1} (ZMod p) (ec73929_6895_1_211 B K H a p (ec73929_6895_1_127 B K H a p fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) ↦ ec73929_6895_1_1583 B K H a p ec_h0 (x₀ i)) (ec73929_6895_1_1641 B K H a p ec_h0 g x₀ ne I fin V M Y Z hM hY hZ y)) (ec73929_6895_1_1549 p ec_h0)) (∀ (z : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int), @Membership.mem.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) (Finset.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int)) (@SetLike.instMembership.{0, 0} (Finset.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int)) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) (@Finset.instSetLike.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int))) F z → @OAI.NumberTheory.ABC.Witt.Jet.{0, 0} p (ec73929_6895_1_1553 B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ZMod p) (ZMod.commRing p) ec_h0 (fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) ↦ ec73929_6895_1_1583 B K H a p ec_h0 (z i)) (ec73929_6895_1_1567 B K H a p) (ec73929_6895_1_1641 B K H a p ec_h0 g x₀ ne I fin V M Y Z hM hY hZ y) (ec73929_6895_1_1658 B K H a p ec_h0 g x₀ ne I fin W' M Y Z hM hY hZ y))) (ec73929_6895_1_1676 B K H a p ec_h0 g x₀ ne I fin W' M Y Z hW hM hY hZ y)

omit g [Fact p.Prime] in
theorem ec73929_6895_1_1688 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (x₀ : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) (ne : @Ne.{1} (ZMod p) (@Int.cast.{0} (ZMod p) (@AddGroupWithOne.toIntCast.{0} (ZMod p) (@Ring.toAddGroupWithOne.{0} (ZMod p) (@DivisionRing.toRing.{0} (ZMod p) (@Field.toDivisionRing.{0} (ZMod p) (@ZMod.instField p ec_h0))))) (x₀ (@Option.none.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))))) (@OfNat.ofNat.{0} (ZMod p) (nat_lit 0) (@Zero.toOfNat0.{0} (ZMod p) (@MulZeroClass.toZero.{0} (ZMod p) (@instMulZeroClassOfSemiring.{0} (ZMod p) (@CommSemiring.toSemiring.{0} (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0))))))))) (F : Finset.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int)) (I : Type) (fin : Fintype.{0} I) (V : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0)) (W' : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0)) (M : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) (Y : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) (Z : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_733 B K H a) (ZMod p) (ec73929_6895_1_726 p ec_h0)), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_941 B K H a))) (ZMod p) (ec73929_6895_1_932 p ec_h0) (@ec73929_6895_1_940 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_957 B K H a p)) W' → ∀ (hM : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1046 B K H a))) (ZMod p) (ec73929_6895_1_1036 p ec_h0) (@ec73929_6895_1_1047 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_1063 B K H a p)) (M i)) (hY : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1147 B K H a))) (ZMod p) (ec73929_6895_1_1142 p ec_h0) (@ec73929_6895_1_1151 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_1168 B K H a p)) (Y i)) (hZ : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1257 B K H a))) (ZMod p) (ec73929_6895_1_1239 p ec_h0) (@ec73929_6895_1_1254 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_1258 B K H a p)) (Z i)) (y : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1459 B K H a))) (ZMod p) (ec73929_6895_1_1441 p ec_h0) (@OAI.NumberTheory.ABC.Witt.scaledWt.{0} (ec73929_6895_1_1459 B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p (ec73929_6895_1_1457 B K H a)) (ec73929_6895_1_49 (ec73929_6895_1_50 (ec73929_6895_1_1457 B K H a (ec73929_6895_1_63 B K H a)) (ec73929_6895_1_83 B)) (ec73929_6895_1_1367 B K H a p)) (Y i)), And (@OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_1553 B K H a))) (ZMod p) (ec73929_6895_1_1544 p ec_h0) (@OAI.NumberTheory.ABC.Witt.energy.{0} (ec73929_6895_1_1553 B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) p) (ec73929_6895_1_121 B (ec73929_6895_1_1562 B K H a p)) (ec73929_6895_1_1657 B K H a p ec_h0 g x₀ ne I fin W' M Y Z hM hY hZ y)) (And (@Ne.{1} (ZMod p) (ec73929_6895_1_211 B K H a p (ec73929_6895_1_127 B K H a p fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) ↦ ec73929_6895_1_1583 B K H a p ec_h0 (x₀ i)) (ec73929_6895_1_1641 B K H a p ec_h0 g x₀ ne I fin V M Y Z hM hY hZ y)) (ec73929_6895_1_1549 p ec_h0)) (∀ (z : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int), @Membership.mem.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) (Finset.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int)) (@SetLike.instMembership.{0, 0} (Finset.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int)) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) (@Finset.instSetLike.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int))) F z → @OAI.NumberTheory.ABC.Witt.Jet.{0, 0} p (ec73929_6895_1_1553 B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ZMod p) (ZMod.commRing p) ec_h0 (fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) ↦ ec73929_6895_1_1583 B K H a p ec_h0 (z i)) (ec73929_6895_1_1567 B K H a p) (ec73929_6895_1_1641 B K H a p ec_h0 g x₀ ne I fin V M Y Z hM hY hZ y) (ec73929_6895_1_1658 B K H a p ec_h0 g x₀ ne I fin W' M Y Z hM hY hZ y))) → And (@OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_1553 B K H a))) (ZMod p) (ec73929_6895_1_1544 p ec_h0) (@ec73929_6895_1_1254 B K H a (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) p) (ec73929_6895_1_49 (ec73929_6895_1_1543 B K) (ec73929_6895_1_1562 B K H a p)) (ec73929_6895_1_1657 B K H a p ec_h0 g x₀ ne I fin W' M Y Z hM hY hZ y)) (And (@OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_1553 B K H a))) (ZMod p) (ec73929_6895_1_1544 p ec_h0) (@OAI.NumberTheory.ABC.Witt.energy.{0} (ec73929_6895_1_1553 B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) p) (ec73929_6895_1_121 B (ec73929_6895_1_1562 B K H a p)) (ec73929_6895_1_1657 B K H a p ec_h0 g x₀ ne I fin W' M Y Z hM hY hZ y)) (And (@Ne.{1} (ZMod p) (ec73929_6895_1_211 B K H a p (ec73929_6895_1_127 B K H a p fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) ↦ ec73929_6895_1_1583 B K H a p ec_h0 (x₀ i)) (ec73929_6895_1_1641 B K H a p ec_h0 g x₀ ne I fin V M Y Z hM hY hZ y)) (ec73929_6895_1_1549 p ec_h0)) (∀ (z : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int), @Membership.mem.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) (Finset.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int)) (@SetLike.instMembership.{0, 0} (Finset.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int)) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) (@Finset.instSetLike.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int))) F z → @OAI.NumberTheory.ABC.Witt.Jet.{0, 0} p (ec73929_6895_1_1553 B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ZMod p) (ZMod.commRing p) ec_h0 (fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) ↦ ec73929_6895_1_1583 B K H a p ec_h0 (z i)) (ec73929_6895_1_1567 B K H a p) (ec73929_6895_1_1641 B K H a p ec_h0 g x₀ ne I fin V M Y Z hM hY hZ y) (ec73929_6895_1_1658 B K H a p ec_h0 g x₀ ne I fin W' M Y Z hM hY hZ y)))) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (x₀ : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) (ne : @Ne.{1} (ZMod p) (@Int.cast.{0} (ZMod p) (@AddGroupWithOne.toIntCast.{0} (ZMod p) (@Ring.toAddGroupWithOne.{0} (ZMod p) (@DivisionRing.toRing.{0} (ZMod p) (@Field.toDivisionRing.{0} (ZMod p) (@ZMod.instField p ec_h0))))) (x₀ (@Option.none.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))))) (@OfNat.ofNat.{0} (ZMod p) (nat_lit 0) (@Zero.toOfNat0.{0} (ZMod p) (@MulZeroClass.toZero.{0} (ZMod p) (@instMulZeroClassOfSemiring.{0} (ZMod p) (@CommSemiring.toSemiring.{0} (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0))))))))) (F : Finset.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int)) (I : Type) (fin : Fintype.{0} I) (V : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0)) (W' : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0)) (M : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) (Y : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) (Z : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_733 B K H a) (ZMod p) (ec73929_6895_1_726 p ec_h0)) (hW : @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_941 B K H a))) (ZMod p) (ec73929_6895_1_932 p ec_h0) (@ec73929_6895_1_940 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_957 B K H a p)) W') (hM : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1046 B K H a))) (ZMod p) (ec73929_6895_1_1036 p ec_h0) (@ec73929_6895_1_1047 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_1063 B K H a p)) (M i)) (hY : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1147 B K H a))) (ZMod p) (ec73929_6895_1_1142 p ec_h0) (@ec73929_6895_1_1151 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_1168 B K H a p)) (Y i)) (hZ : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1257 B K H a))) (ZMod p) (ec73929_6895_1_1239 p ec_h0) (@ec73929_6895_1_1254 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_1258 B K H a p)) (Z i)) (y : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1459 B K H a))) (ZMod p) (ec73929_6895_1_1441 p ec_h0) (@OAI.NumberTheory.ABC.Witt.scaledWt.{0} (ec73929_6895_1_1459 B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p (ec73929_6895_1_1457 B K H a)) (ec73929_6895_1_49 (ec73929_6895_1_50 (ec73929_6895_1_1457 B K H a (ec73929_6895_1_63 B K H a)) (ec73929_6895_1_83 B)) (ec73929_6895_1_1367 B K H a p)) (Y i)) ↦ @And.intro (@OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_1553 B K H a))) (ZMod p) (ec73929_6895_1_1544 p ec_h0) (@ec73929_6895_1_1254 B K H a (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) p) (ec73929_6895_1_49 (ec73929_6895_1_1543 B K) (ec73929_6895_1_1562 B K H a p)) (ec73929_6895_1_1657 B K H a p ec_h0 g x₀ ne I fin W' M Y Z hM hY hZ y)) (And (@OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_1553 B K H a))) (ZMod p) (ec73929_6895_1_1544 p ec_h0) (@OAI.NumberTheory.ABC.Witt.energy.{0} (ec73929_6895_1_1553 B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) p) (ec73929_6895_1_121 B (ec73929_6895_1_1562 B K H a p)) (ec73929_6895_1_1657 B K H a p ec_h0 g x₀ ne I fin W' M Y Z hM hY hZ y)) (And (@Ne.{1} (ZMod p) (ec73929_6895_1_211 B K H a p (ec73929_6895_1_127 B K H a p fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) ↦ ec73929_6895_1_1583 B K H a p ec_h0 (x₀ i)) (ec73929_6895_1_1641 B K H a p ec_h0 g x₀ ne I fin V M Y Z hM hY hZ y)) (ec73929_6895_1_1549 p ec_h0)) (∀ (z : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int), @Membership.mem.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) (Finset.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int)) (@SetLike.instMembership.{0, 0} (Finset.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int)) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) (@Finset.instSetLike.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int))) F z → @OAI.NumberTheory.ABC.Witt.Jet.{0, 0} p (ec73929_6895_1_1553 B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ZMod p) (ZMod.commRing p) ec_h0 (fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) ↦ ec73929_6895_1_1583 B K H a p ec_h0 (z i)) (ec73929_6895_1_1567 B K H a p) (ec73929_6895_1_1641 B K H a p ec_h0 g x₀ ne I fin V M Y Z hM hY hZ y) (ec73929_6895_1_1658 B K H a p ec_h0 g x₀ ne I fin W' M Y Z hM hY hZ y)))) (ec73929_6895_1_1677 B K H a p ec_h0 g x₀ ne I fin W' M Y Z hW hM hY hZ y)

omit g [Fact p.Prime] in
theorem ec73929_6895_1_1793 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)), @NonUnitalAlgHomClass.{0, 0, 0, 0} (@AlgHom.{0, 0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (ec73929_6895_1_59 p ec_h0) (ec73929_6895_1_155 B K H a p ec_h0) (ec73929_6895_1_151 B K H a p ec_h0) (ec73929_6895_1_181 B K H a p ec_h0) (ec73929_6895_1_178 B K H a p ec_h0)) (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@Semiring.toMonoid.{0} (ZMod p) (@CommSemiring.toSemiring.{0} (ZMod p) (ec73929_6895_1_59 p ec_h0))) (@NonAssocSemiring.toNonUnitalNonAssocSemiring.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@Semiring.toNonAssocSemiring.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (ec73929_6895_1_155 B K H a p ec_h0))) (@NonAssocSemiring.toNonUnitalNonAssocSemiring.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@Semiring.toNonAssocSemiring.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (ec73929_6895_1_151 B K H a p ec_h0))) (@Module.toDistribMulAction.{0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@CommSemiring.toSemiring.{0} (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@Semiring.toAddCommMonoid.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (ec73929_6895_1_155 B K H a p ec_h0)) (@Algebra.toModule.{0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (ec73929_6895_1_59 p ec_h0) (ec73929_6895_1_155 B K H a p ec_h0) (ec73929_6895_1_181 B K H a p ec_h0))) (@Module.toDistribMulAction.{0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@CommSemiring.toSemiring.{0} (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@Semiring.toAddCommMonoid.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (ec73929_6895_1_151 B K H a p ec_h0)) (@Algebra.toModule.{0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (ec73929_6895_1_59 p ec_h0) (ec73929_6895_1_151 B K H a p ec_h0) (ec73929_6895_1_178 B K H a p ec_h0))) (ec73929_6895_1_210 B K H a p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1724 B K H a p ec_h0

end Augmented

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_HermiteCost
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatMstar _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN_1 _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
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

variable (hf : InterpolationScale P f) (hc : Count C f m ν)
include hf hc

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_163 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1337128461708882217980) ec85815_3236_1_159

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_186 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1337128461708882217980) ec85815_3236_1_163

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_201 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1337128461708882217980) ec85815_3236_1_186

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_221 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1337128461708882217980) ec85815_3236_1_201

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_228 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1337128461708882217980) ec85815_3236_1_221

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_239 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1337128461708882217980) ec85815_3236_1_228

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_247 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1337128461708882217980) ec85815_3236_1_239

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_251 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1337128461708882217980) ec85815_3236_1_247

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_260 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1337128461708882217980) ec85815_3236_1_251

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_269 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1337128461708882217980) ec85815_3236_1_260

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_275 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1337128461708882217980) ec85815_3236_1_269

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_285 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1337128461708882217980) ec85815_3236_1_275

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_291 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1337128461708882217980) ec85815_3236_1_285

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_296 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1337128461708882217980) ec85815_3236_1_291

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_300 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1337128461708882217980) ec85815_3236_1_296

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_304 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1337128461708882217980) ec85815_3236_1_300

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_318 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1337128461708882217980) ec85815_3236_1_304

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_337 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1337128461708882217980) ec85815_3236_1_318

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_341 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1337128461708882217980) ec85815_3236_1_337

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_709 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1337128461708882217980) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1337128461708882217980) ec85815_3236_1_149) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1337128461708882217980) ec85815_3236_1_149 (ec85815_3236_1_255 P) (ec85815_3236_1_610 P)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_735 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48883067041668) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48883067041668) ec85815_3236_1_130) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48883067041668) ec85815_3236_1_130 (ec85815_3236_1_224 P) (ec85815_3236_1_689 P)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_740 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22915844) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22915844) ec85815_3236_1_115) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22915844) ec85815_3236_1_115 (ec85815_3236_1_387 P C f) (ec85815_3236_1_618 f)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_757 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1337128461708882217980) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1337128461708882217980) ec85815_3236_1_159) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1337128461708882217980) ec85815_3236_1_159 (ec85815_3236_1_243 P) (ec85815_3236_1_709 P)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_758 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48883067041668) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48883067041668) ec85815_3236_1_147) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48883067041668) ec85815_3236_1_147 ec85815_3236_1_36 (ec85815_3236_1_735 P)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_760 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22915844) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22915844) ec85815_3236_1_131) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22915844) ec85815_3236_1_131 ec85815_3236_1_33 (ec85815_3236_1_740 P C f)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_781 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22915844) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22915844) ec85815_3236_1_151) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22915844) ec85815_3236_1_151 ec85815_3236_1_37 (ec85815_3236_1_760 P C f)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_782 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48883067041668) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48883067041668) ec85815_3236_1_158) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48883067041668) ec85815_3236_1_158 (ec85815_3236_1_94 P) (ec85815_3236_1_758 P)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_793 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1337128461708882217980) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1337128461708882217980) ec85815_3236_1_163) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1337128461708882217980) ec85815_3236_1_163 (ec85815_3236_1_206 P) (ec85815_3236_1_757 P)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_794 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22915844) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22915844) ec85815_3236_1_157) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22915844) ec85815_3236_1_157 ec85815_3236_1_39 (ec85815_3236_1_781 P C f)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_810 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22915844) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22915844) ec85815_3236_1_167) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22915844) ec85815_3236_1_167 (ec85815_3236_1_42 P) (ec85815_3236_1_794 P C f)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_817 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1337128461708882217980) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1337128461708882217980) ec85815_3236_1_186) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1337128461708882217980) ec85815_3236_1_186 (ec85815_3236_1_173 P) (ec85815_3236_1_793 P)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_820 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22915844) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22915844) ec85815_3236_1_181) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22915844) ec85815_3236_1_181 ec85815_3236_1_35 (ec85815_3236_1_810 P C f)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_835 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22915844) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22915844) ec85815_3236_1_197) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22915844) ec85815_3236_1_197 ec85815_3236_1_31 (ec85815_3236_1_820 P C f)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_837 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48883067041668) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48883067041668) ec85815_3236_1_165) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48883067041668) ec85815_3236_1_165 (ec85815_3236_1_477 P) (ec85815_3236_1_782 P)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_845 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1337128461708882217980) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1337128461708882217980) ec85815_3236_1_201) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1337128461708882217980) ec85815_3236_1_201 (ec85815_3236_1_272 P) (ec85815_3236_1_817 P)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_856 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48883067041668) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48883067041668) ec85815_3236_1_179) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48883067041668) ec85815_3236_1_179 ec85815_3236_1_240 (ec85815_3236_1_837 P)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_857 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22915844) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22915844) ec85815_3236_1_222) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22915844) ec85815_3236_1_222 (ec85815_3236_1_262 P C f) (ec85815_3236_1_835 P C f)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_864 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1337128461708882217980) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1337128461708882217980) ec85815_3236_1_221) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1337128461708882217980) ec85815_3236_1_221 (ec85815_3236_1_264 P) (ec85815_3236_1_845 P)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_867 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48883067041668) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48883067041668) ec85815_3236_1_198) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48883067041668) ec85815_3236_1_198 ec85815_3236_1_33 (ec85815_3236_1_856 P)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_869 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22915844) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22915844) ec85815_3236_1_229) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22915844) ec85815_3236_1_229 (ec85815_3236_1_187 f) (ec85815_3236_1_857 P C f)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_870 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48883067041668) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48883067041668) ec85815_3236_1_220) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48883067041668) ec85815_3236_1_220 (ec85815_3236_1_42 P) (ec85815_3236_1_867 P)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_873 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1337128461708882217980) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1337128461708882217980) ec85815_3236_1_228) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1337128461708882217980) ec85815_3236_1_228 (ec85815_3236_1_262 P C f) (ec85815_3236_1_864 P)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_874 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22915844) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22915844) ec85815_3236_1_241) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22915844) ec85815_3236_1_241 (ec85815_3236_1_101 P C) (ec85815_3236_1_869 P C f)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_875 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48883067041668) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48883067041668) ec85815_3236_1_233) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48883067041668) ec85815_3236_1_233 ec85815_3236_1_35 (ec85815_3236_1_870 P)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_886 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1337128461708882217980) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1337128461708882217980) ec85815_3236_1_239) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1337128461708882217980) ec85815_3236_1_239 (ec85815_3236_1_187 f) (ec85815_3236_1_873 P C f)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_889 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48883067041668) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48883067041668) ec85815_3236_1_238) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48883067041668) ec85815_3236_1_238 (ec85815_3236_1_236 P) (ec85815_3236_1_875 P)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_892 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1337128461708882217980) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1337128461708882217980) ec85815_3236_1_247) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1337128461708882217980) ec85815_3236_1_247 (ec85815_3236_1_101 P C) (ec85815_3236_1_886 P C f)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_893 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48883067041668) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48883067041668) ec85815_3236_1_249) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48883067041668) ec85815_3236_1_249 ec85815_3236_1_31 (ec85815_3236_1_889 P)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_894 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1337128461708882217980) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1337128461708882217980) ec85815_3236_1_251) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1337128461708882217980) ec85815_3236_1_251 (ec85815_3236_1_224 P) (ec85815_3236_1_892 P C f)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_895 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48883067041668) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48883067041668) ec85815_3236_1_252) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48883067041668) ec85815_3236_1_252 (ec85815_3236_1_217 P) (ec85815_3236_1_893 P)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_897 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22915844) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22915844) ec85815_3236_1_248) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22915844) ec85815_3236_1_248 (ec85815_3236_1_662 P f m ν) (ec85815_3236_1_874 P C f)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_899 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1337128461708882217980) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1337128461708882217980) ec85815_3236_1_260) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1337128461708882217980) ec85815_3236_1_260 (ec85815_3236_1_94 P) (ec85815_3236_1_894 P C f)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_904 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1337128461708882217980) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1337128461708882217980) ec85815_3236_1_269) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1337128461708882217980) ec85815_3236_1_269 (ec85815_3236_1_202 P) (ec85815_3236_1_899 P C f)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_906 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48883067041668) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48883067041668) ec85815_3236_1_258) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48883067041668) ec85815_3236_1_258 (ec85815_3236_1_529 P) (ec85815_3236_1_895 P)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_908 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1337128461708882217980) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1337128461708882217980) ec85815_3236_1_275) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1337128461708882217980) ec85815_3236_1_275 (ec85815_3236_1_32 P) (ec85815_3236_1_904 P C f)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_911 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22915844) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22915844) ec85815_3236_1_256) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22915844) ec85815_3236_1_256 (ec85815_3236_1_598 P f) (ec85815_3236_1_897 P C f m ν)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_914 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1337128461708882217980) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1337128461708882217980) ec85815_3236_1_285) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1337128461708882217980) ec85815_3236_1_285 (ec85815_3236_1_59 P) (ec85815_3236_1_908 P C f)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_916 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48883067041668) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48883067041668) ec85815_3236_1_268) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48883067041668) ec85815_3236_1_268 (ec85815_3236_1_347 P) (ec85815_3236_1_906 P)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_917 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22915844) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22915844) ec85815_3236_1_259) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22915844) ec85815_3236_1_259 (ec85815_3236_1_166 m ν) (ec85815_3236_1_911 P C f m ν)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_918 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1337128461708882217980) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1337128461708882217980) ec85815_3236_1_291) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1337128461708882217980) ec85815_3236_1_291 (ec85815_3236_1_7 f) (ec85815_3236_1_914 P C f)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_921 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48883067041668) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48883067041668) ec85815_3236_1_281) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48883067041668) ec85815_3236_1_281 (ec85815_3236_1_187 f) (ec85815_3236_1_916 P)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_922 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1337128461708882217980) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1337128461708882217980) ec85815_3236_1_296) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1337128461708882217980) ec85815_3236_1_296 ec85815_3236_1_240 (ec85815_3236_1_918 P C f)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_923 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48883067041668) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48883067041668) ec85815_3236_1_286) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48883067041668) ec85815_3236_1_286 (ec85815_3236_1_7 f) (ec85815_3236_1_921 P f)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_924 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22915844) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22915844) ec85815_3236_1_271) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22915844) ec85815_3236_1_271 (ec85815_3236_1_390 P C) (ec85815_3236_1_917 P C f m ν)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_926 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1337128461708882217980) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1337128461708882217980) ec85815_3236_1_300) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1337128461708882217980) ec85815_3236_1_300 ec85815_3236_1_33 (ec85815_3236_1_922 P C f)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_927 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48883067041668) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48883067041668) ec85815_3236_1_290) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48883067041668) ec85815_3236_1_290 (ec85815_3236_1_189 P) (ec85815_3236_1_923 P f)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_928 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1337128461708882217980) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1337128461708882217980) ec85815_3236_1_304) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1337128461708882217980) ec85815_3236_1_304 ec85815_3236_1_36 (ec85815_3236_1_926 P C f)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_931 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22915844) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22915844) ec85815_3236_1_279) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22915844) ec85815_3236_1_279 (ec85815_3236_1_330 P) (ec85815_3236_1_924 P C f m ν)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_933 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48883067041668) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48883067041668) ec85815_3236_1_297) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48883067041668) ec85815_3236_1_297 (ec85815_3236_1_209 P) (ec85815_3236_1_927 P f)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_934 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1337128461708882217980) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1337128461708882217980) ec85815_3236_1_318) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1337128461708882217980) ec85815_3236_1_318 ec85815_3236_1_35 (ec85815_3236_1_928 P C f)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_935 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22915844) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22915844) ec85815_3236_1_287) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22915844) ec85815_3236_1_287 (ec85815_3236_1_218 f) (ec85815_3236_1_931 P C f m ν)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_940 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48883067041668) ec85815_3236_1_298 (ec85815_3236_1_933 P f)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_952 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1337128461708882217980) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1337128461708882217980) ec85815_3236_1_337) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1337128461708882217980) ec85815_3236_1_337 ec85815_3236_1_31 (ec85815_3236_1_934 P C f)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_954 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22915844) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22915844) ec85815_3236_1_293) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22915844) ec85815_3236_1_293 (ec85815_3236_1_195 f) (ec85815_3236_1_935 P C f m ν)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_957 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1337128461708882217980) ec85815_3236_1_341 (ec85815_3236_1_952 P C f)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_969 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22915844) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22915844) ec85815_3236_1_294) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22915844) ec85815_3236_1_294 (ec85815_3236_1_7 f) (ec85815_3236_1_954 P C f m ν)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_974 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22915844) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22915844) ec85815_3236_1_299) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22915844) ec85815_3236_1_299 (ec85815_3236_1_436 P f) (ec85815_3236_1_969 P C f m ν)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_982 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22915844) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22915844) ec85815_3236_1_309) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22915844) ec85815_3236_1_309 (ec85815_3236_1_288 P) (ec85815_3236_1_974 P C f m ν)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_983 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22915844) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22915844) ec85815_3236_1_323) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22915844) ec85815_3236_1_323 (ec85815_3236_1_75 m) (ec85815_3236_1_982 P C f m ν)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_986 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22915844) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22915844) ec85815_3236_1_333) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22915844) ec85815_3236_1_333 (ec85815_3236_1_63 ν) (ec85815_3236_1_983 P C f m ν)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_988 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22915844) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22915844) ec85815_3236_1_342) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22915844) ec85815_3236_1_342 (ec85815_3236_1_227 P) (ec85815_3236_1_986 P C f m ν)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_991 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22915844) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22915844) ec85815_3236_1_350) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22915844) ec85815_3236_1_350 ec85815_3236_1_40 (ec85815_3236_1_988 P C f m ν)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_992 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22915844) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22915844) ec85815_3236_1_362) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22915844) ec85815_3236_1_362 (ec85815_3236_1_332 P) (ec85815_3236_1_991 P C f m ν)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_994 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22915844) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22915844) ec85815_3236_1_374) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22915844) ec85815_3236_1_374 (ec85815_3236_1_284 P) (ec85815_3236_1_992 P C f m ν)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_997 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22915844) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22915844) ec85815_3236_1_381) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22915844) ec85815_3236_1_381 (ec85815_3236_1_94 P) (ec85815_3236_1_994 P C f m ν)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_998 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22915844) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22915844) ec85815_3236_1_392) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22915844) ec85815_3236_1_392 ec85815_3236_1_36 (ec85815_3236_1_997 P C f m ν)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_999 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22915844) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22915844) ec85815_3236_1_402) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22915844) ec85815_3236_1_402 (ec85815_3236_1_224 P) (ec85815_3236_1_998 P C f m ν)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_1000 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22915844) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22915844) ec85815_3236_1_408) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22915844) ec85815_3236_1_408 (ec85815_3236_1_231 P) (ec85815_3236_1_999 P C f m ν)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_1001 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22915844) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22915844) ec85815_3236_1_415) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22915844) ec85815_3236_1_415 (ec85815_3236_1_203 P) (ec85815_3236_1_1000 P C f m ν)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_1003 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22915844) ec85815_3236_1_422 (ec85815_3236_1_1001 P C f m ν)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_1814 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_253 P C f

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_1821 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_3236_1_383 P C

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_1822 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → Nat → Nat → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_660 P f m ν

def leak (P : ProbeParameters) (f : ℝ) :=
  10 * (P.s : ℝ)^3 * f ^ 5 / P.σ.a

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_0 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_3 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_4 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Nat :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup.q P C

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_5 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_7 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51007404630972) (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_10 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 84) (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_11 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_13 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_16 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4) (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_25 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) ec85815_4058_1_3

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_26 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_4058_1_9 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_30 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4) ec85815_4058_1_13 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4) ec85815_4058_1_13

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_32 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec85815_4058_1_0

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_35 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec85815_4058_1_11

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_36 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 84) ec85815_4058_1_10

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_39 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51007404630972) ec85815_4058_1_7

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_40 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_4058_1_17 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_44 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_4058_1_5 P)

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_51 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_4058_1_9 (ec85815_4058_1_4 P C)

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_68 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_4058_1_26 P)

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_86 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) ec85815_4058_1_57 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004))

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_89 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 51007404630972) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51007404630972) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 51007404630972) (nat_lit 1) ec85815_4058_1_57 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 51007404630972))

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_96 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_4058_1_92 (ec85815_4058_1_5 P)

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_112 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_4058_1_96 P ec85815_4058_1_38

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_120 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_4058_1_112 P)

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_128 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) :=
  fun (f : Real) ↦ ec85815_4058_1_16 (ec85815_4058_1_117 f) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4))

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_129 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1)) :=
  fun (f : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) (nat_lit 1) (ec85815_4058_1_117 f) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44))

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_130 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 84) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 84) (nat_lit 1)) :=
  fun (f : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 84) (nat_lit 1) (ec85815_4058_1_117 f) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 84))

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_134 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_4058_1_67 ec85815_4058_1_107 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_135 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ Real.exp (ec85815_4058_1_134 P)

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_139 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (f : Real) ↦ ec85815_4058_1_30 (ec85815_4058_1_128 f)

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_140 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4058_1_67 (ec85815_4058_1_100 f) (ec85815_4058_1_51 P C)

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_141 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_4058_1_135 P)

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_146 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (ec85815_4058_1_40 P) ec85815_4058_1_110

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_147 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ Real.exp (ec85815_4058_1_146 P)

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_148 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_4058_1_67 (ec85815_4058_1_40 P) ec85815_4058_1_119

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_152 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4058_1_16 (ec85815_4058_1_140 P C f) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4))

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_153 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_4058_1_147 P)

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_156 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) ec85815_4058_1_3) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) ec85815_4058_1_3 ec85815_4058_1_127 ec85815_4058_1_86

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_157 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4058_1_30 (ec85815_4058_1_152 P C f)

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_164 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 51007404630972) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51007404630972) ec85815_4058_1_7) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 51007404630972) ec85815_4058_1_7 (ec85815_4058_1_141 P) ec85815_4058_1_89

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_169 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec85815_4058_1_25 ec85815_4058_1_156

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_192 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4058_1_67 (ec85815_4058_1_140 P C f) ec85815_4058_1_118

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_197 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) (ec85815_4058_1_192 P C f) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_215 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec85815_4058_1_0) :=
  fun (f : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) ec85815_4058_1_0 (ec85815_4058_1_165 f) (ec85815_4058_1_129 f)

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_216 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 84) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 84) ec85815_4058_1_10) :=
  fun (f : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 84) ec85815_4058_1_10 (ec85815_4058_1_163 f) (ec85815_4058_1_130 f)

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_222 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 51007404630972) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51007404630972) ec85815_4058_1_39) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 51007404630972) ec85815_4058_1_39 (ec85815_4058_1_134 P) (ec85815_4058_1_164 P)

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_229 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec85815_4058_1_32 (ec85815_4058_1_215 f)

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_234 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 84) ec85815_4058_1_36 (ec85815_4058_1_216 f)

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_249 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec85815_4058_1_11) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec85815_4058_1_11 (ec85815_4058_1_140 P C f) (ec85815_4058_1_197 P C f)

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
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
@[reducible] noncomputable def ec27420_2864_1_547 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec27420_2864_1_82 ec27420_2864_1_512

omit hy in
@[reducible] noncomputable def ec27420_2864_1_552 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec27420_2864_1_74 ec27420_2864_1_513

omit hy in
@[reducible] noncomputable def ec27420_2864_1_566 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4531024) ec27420_2864_1_78 (ec27420_2864_1_520 P)

omit hy in
@[reducible] noncomputable def ec27420_2864_1_575 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec27420_2864_1_136 ec27420_2864_1_532

omit hy in
@[reducible] noncomputable def ec27420_2864_1_724 :
    Nat :=
  Nat.add ec27420_2864_1_665 ec27420_2864_1_672

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end


