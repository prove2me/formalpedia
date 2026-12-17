-- Prove2me | Definitions.hex_8b.hex_b5.Def_OAIQ844VE444
-- name    : OAIQ844VE444
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T23:58:03.864643+00:00
-- url     : https://prove2.me/theorems/8bb545ba-1ffb-5ef7-807c-ebc30bae62af
-- title:
--   Definitions bundle OAIQ844VE444 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 162 declarations of OpenAI's Lean: 105 definitions and 57 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_580`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_587`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_598`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_610`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_615`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_618`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_619`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_657`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_660`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_662`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_689`, `OAI.NumberTheory.Transcendence.Effective.ec23517_9587_1_496`, `OAI.NumberTheory.Transcendence.Effective.ec23517_9587_1_497`, `OAI.NumberTheory.Transcendence.Effective.ec23517_9587_1_498`, `OAI.NumberTheory.Transcendence.Effective.ec23517_9587_1_499`, `OAI.NumberTheory.Transcendence.Effective.ec23517_9587_1_501`, `OAI.NumberTheory.Transcendence.Effective.ec23517_9587_1_502`, `OAI.NumberTheory.Transcendence.Effective.ec23517_9587_1_503`, `OAI.NumberTheory.Transcendence.Effective.ec23517_9587_1_504`, `OAI.NumberTheory.Transcendence.Effective.ec23517_9587_1_505`, `OAI.NumberTheory.Transcendence.Effective.ec23517_9587_1_506`, `OAI.NumberTheory.Transcendence.Effective.ec23517_9587_1_507`, `OAI.NumberTheory.Transcendence.Effective.ec23517_9587_1_508`, `OAI.NumberTheory.Transcendence.Effective.ec23517_9587_1_509`, `OAI.NumberTheory.Transcendence.Effective.ec23517_9587_1_510`, `OAI.NumberTheory.Transcendence.Effective.ec23517_9587_1_513`, `OAI.NumberTheory.Transcendence.Effective.ec23517_9587_1_514`, `OAI.NumberTheory.Transcendence.Effective.ec23517_9587_1_515`, `OAI.NumberTheory.Transcendence.Effective.ec23517_9587_1_516`, `OAI.NumberTheory.Transcendence.Effective.ec23517_9587_1_517`, `OAI.NumberTheory.Transcendence.Effective.ec23517_9587_1_518`, `OAI.NumberTheory.Transcendence.Effective.ec23517_9587_1_519`, `OAI.NumberTheory.Transcendence.Effective.ec23517_9587_1_520`, `OAI.NumberTheory.Transcendence.Effective.ec23517_9587_1_521`, `OAI.NumberTheory.Transcendence.Effective.ec23517_9587_1_523`, `OAI.NumberTheory.Transcendence.Effective.ec23517_9587_1_524`, `OAI.NumberTheory.Transcendence.Effective.ec23517_9587_1_525`, `OAI.NumberTheory.Transcendence.Effective.ec23517_9587_1_526`, `OAI.NumberTheory.Transcendence.Effective.ec23517_9587_1_527`, `OAI.NumberTheory.Transcendence.Effective.ec23517_9587_1_528` and 65 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_GluingCorrection`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/GluingCorrection.lean), [`EffectiveVojta_Jacobian_ShortRows`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ShortRows.lean), [`EffectiveVojta_Obstruction_HermiteCost`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/HermiteCost.lean), [`EffectiveVojta_Obstruction_PaddedPath`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/PaddedPath.lean), [`Transcendence_Eff_External`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Eff/External.lean).
--
--   **Imports.** It imports the published bundle `Def_VojtaEffective`; the bundles `OAIQ844VE434`, `OAIQ844VE435`, `OAIQ844VE436` and `OAIQ844VE437` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE448`, `OAIQ844VE449` and `OAIQ844VE455`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Category.Ring.Basic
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
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.WithTop
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.CoeffList
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Ring.TransferInstance
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Polynomial.Basic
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
import Mathlib.Computability.PartrecCode
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Finsupp.Option
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Permutation
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.Fold
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Real.Basic
import Mathlib.Data.Sym.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Perfect
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Prod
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
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Localization.Basic
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.WittVector.Identities
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.GCongr
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_a8.hex_3e.Def_VojtaEffective
import Definitions.hex_50.hex_7d.Def_OAIQ844VE434
import Definitions.hex_1c.hex_12.Def_OAIQ844VE435
import Definitions.hex_c8.hex_72.Def_OAIQ844VE436
import Definitions.hex_6c.hex_ce.Def_OAIQ844VE437

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_GluingCorrection
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0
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
theorem ec73929_6895_1_1666 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (x₀ : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) (ne : @Ne.{1} (ZMod p) (@Int.cast.{0} (ZMod p) (@AddGroupWithOne.toIntCast.{0} (ZMod p) (@Ring.toAddGroupWithOne.{0} (ZMod p) (@DivisionRing.toRing.{0} (ZMod p) (@Field.toDivisionRing.{0} (ZMod p) (@ZMod.instField p ec_h0))))) (x₀ (@Option.none.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))))) (@OfNat.ofNat.{0} (ZMod p) (nat_lit 0) (@Zero.toOfNat0.{0} (ZMod p) (@MulZeroClass.toZero.{0} (ZMod p) (@instMulZeroClassOfSemiring.{0} (ZMod p) (@CommSemiring.toSemiring.{0} (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0))))))))) (I : Type) (fin : Fintype.{0} I) (M : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) (Y : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) (Z : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_733 B K H a) (ZMod p) (ec73929_6895_1_726 p ec_h0)) (hM : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1046 B K H a))) (ZMod p) (ec73929_6895_1_1036 p ec_h0) (@ec73929_6895_1_1047 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_1063 B K H a p)) (M i)) (hY : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1147 B K H a))) (ZMod p) (ec73929_6895_1_1142 p ec_h0) (@ec73929_6895_1_1151 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_1168 B K H a p)) (Y i)) (hZ : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1257 B K H a))) (ZMod p) (ec73929_6895_1_1239 p ec_h0) (@ec73929_6895_1_1254 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_1258 B K H a p)) (Z i)) (y : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1459 B K H a))) (ZMod p) (ec73929_6895_1_1441 p ec_h0) (@OAI.NumberTheory.ABC.Witt.scaledWt.{0} (ec73929_6895_1_1459 B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p (ec73929_6895_1_1457 B K H a)) (ec73929_6895_1_49 (ec73929_6895_1_50 (ec73929_6895_1_1457 B K H a (ec73929_6895_1_63 B K H a)) (ec73929_6895_1_83 B)) (ec73929_6895_1_1367 B K H a p)) (Y i)), @Eq.{1} (ZMod p) (ec73929_6895_1_1557 p ec_h0 I fin (ec73929_6895_1_1552 p ec_h0 I)) (ec73929_6895_1_1546 p ec_h0) → @Eq.{1} (ZMod p) (ec73929_6895_1_1640 B K H a p ec_h0 g x₀ ne I fin M Y Z hM hY hZ y) (ec73929_6895_1_1546 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (x₀ : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) (ne : @Ne.{1} (ZMod p) (@Int.cast.{0} (ZMod p) (@AddGroupWithOne.toIntCast.{0} (ZMod p) (@Ring.toAddGroupWithOne.{0} (ZMod p) (@DivisionRing.toRing.{0} (ZMod p) (@Field.toDivisionRing.{0} (ZMod p) (@ZMod.instField p ec_h0))))) (x₀ (@Option.none.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))))) (@OfNat.ofNat.{0} (ZMod p) (nat_lit 0) (@Zero.toOfNat0.{0} (ZMod p) (@MulZeroClass.toZero.{0} (ZMod p) (@instMulZeroClassOfSemiring.{0} (ZMod p) (@CommSemiring.toSemiring.{0} (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0))))))))) (I : Type) (fin : Fintype.{0} I) (M : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) (Y : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) (Z : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_733 B K H a) (ZMod p) (ec73929_6895_1_726 p ec_h0)) (hM : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1046 B K H a))) (ZMod p) (ec73929_6895_1_1036 p ec_h0) (@ec73929_6895_1_1047 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_1063 B K H a p)) (M i)) (hY : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1147 B K H a))) (ZMod p) (ec73929_6895_1_1142 p ec_h0) (@ec73929_6895_1_1151 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_1168 B K H a p)) (Y i)) (hZ : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1257 B K H a))) (ZMod p) (ec73929_6895_1_1239 p ec_h0) (@ec73929_6895_1_1254 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_1258 B K H a p)) (Z i)) (y : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1459 B K H a))) (ZMod p) (ec73929_6895_1_1441 p ec_h0) (@OAI.NumberTheory.ABC.Witt.scaledWt.{0} (ec73929_6895_1_1459 B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p (ec73929_6895_1_1457 B K H a)) (ec73929_6895_1_49 (ec73929_6895_1_50 (ec73929_6895_1_1457 B K H a (ec73929_6895_1_63 B K H a)) (ec73929_6895_1_83 B)) (ec73929_6895_1_1367 B K H a p)) (Y i)) ↦ @ec73929_6895_1_7 p (ec73929_6895_1_1640 B K H a p ec_h0 g x₀ ne I fin M Y Z hM hY hZ y) (ec73929_6895_1_1557 p ec_h0 I fin (ec73929_6895_1_1552 p ec_h0 I)) (ec73929_6895_1_1546 p ec_h0) (@Finset.sum_congr.{0, 0} I (ZMod p) (ec73929_6895_1_1541 I fin) (ec73929_6895_1_1541 I fin) (ec73929_6895_1_1542 p ec_h0) (ec73929_6895_1_1638 B K H a p ec_h0 g x₀ ne I M Y Z hM hY hZ y) (ec73929_6895_1_1552 p ec_h0 I) (@Eq.refl.{1} (Finset.{0} I) (ec73929_6895_1_1541 I fin)) fun (x : I) (a_1 : @Membership.mem.{0, 0} I (Finset.{0} I) (@SetLike.instMembership.{0, 0} (Finset.{0} I) I (@Finset.instSetLike.{0} I)) (ec73929_6895_1_1541 I fin) x) ↦ @And.left (@Eq.{1} (ZMod p) (ec73929_6895_1_1614 B K H a p ec_h0 x₀ (ec73929_6895_1_1664 B K H a p ec_h0 g x₀ ne I M Y Z hM hY hZ y x)) (ec73929_6895_1_1549 p ec_h0)) (∀ (x_1 : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int), @OAI.NumberTheory.ABC.Witt.Jet.{0, 0} p (ec73929_6895_1_1662 B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ZMod p) (ZMod.commRing p) ec_h0 (ec73929_6895_1_1579 B K H a p ec_h0 (ec73929_6895_1_1559 B K H a x_1)) (ec73929_6895_1_1663 B K H a p) (Y x) (ec73929_6895_1_1606 B K H a p ec_h0 (Z x)) → @OAI.NumberTheory.ABC.Witt.Jet.{0, 0} p (ec73929_6895_1_1662 B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ZMod p) (ZMod.commRing p) ec_h0 (ec73929_6895_1_1595 B K H a p ec_h0 x_1) (ec73929_6895_1_1663 B K H a p) (ec73929_6895_1_1582 B K H a p ec_h0 (ec73929_6895_1_1577 B K H a p ec_h0 (ec73929_6895_1_1602 B K H a p ec_h0 (M x) (Y x))) (ec73929_6895_1_1664 B K H a p ec_h0 g x₀ ne I M Y Z hM hY hZ y x)) (ec73929_6895_1_1607 B K H a p ec_h0 (ec73929_6895_1_1665 B K H a p ec_h0 g x₀ ne I M Y Z hM hY hZ y x))) (@And.right (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_6895_1_1662 B K H a) p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_1543 B K) (ec73929_6895_1_86 B) (ec73929_6895_1_1665 B K H a p ec_h0 g x₀ ne I M Y Z hM hY hZ y x)) (And (@Eq.{1} (ZMod p) (ec73929_6895_1_1614 B K H a p ec_h0 x₀ (ec73929_6895_1_1664 B K H a p ec_h0 g x₀ ne I M Y Z hM hY hZ y x)) (ec73929_6895_1_1549 p ec_h0)) (∀ (x_1 : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int), @OAI.NumberTheory.ABC.Witt.Jet.{0, 0} p (ec73929_6895_1_1662 B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ZMod p) (ZMod.commRing p) ec_h0 (ec73929_6895_1_1579 B K H a p ec_h0 (ec73929_6895_1_1559 B K H a x_1)) (ec73929_6895_1_1663 B K H a p) (Y x) (ec73929_6895_1_1606 B K H a p ec_h0 (Z x)) → @OAI.NumberTheory.ABC.Witt.Jet.{0, 0} p (ec73929_6895_1_1662 B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ZMod p) (ZMod.commRing p) ec_h0 (ec73929_6895_1_1595 B K H a p ec_h0 x_1) (ec73929_6895_1_1663 B K H a p) (ec73929_6895_1_1582 B K H a p ec_h0 (ec73929_6895_1_1577 B K H a p ec_h0 (ec73929_6895_1_1602 B K H a p ec_h0 (M x) (Y x))) (ec73929_6895_1_1664 B K H a p ec_h0 g x₀ ne I M Y Z hM hY hZ y x)) (ec73929_6895_1_1607 B K H a p ec_h0 (ec73929_6895_1_1665 B K H a p ec_h0 g x₀ ne I M Y Z hM hY hZ y x)))) (@And.right (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_6895_1_1662 B K H a) p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_1555 B K H a) (ec73929_6895_1_86 B) (ec73929_6895_1_1664 B K H a p ec_h0 g x₀ ne I M Y Z hM hY hZ y x)) (And (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_6895_1_1662 B K H a) p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_1543 B K) (ec73929_6895_1_86 B) (ec73929_6895_1_1665 B K H a p ec_h0 g x₀ ne I M Y Z hM hY hZ y x)) (And (@Eq.{1} (ZMod p) (ec73929_6895_1_1614 B K H a p ec_h0 x₀ (ec73929_6895_1_1664 B K H a p ec_h0 g x₀ ne I M Y Z hM hY hZ y x)) (ec73929_6895_1_1549 p ec_h0)) (∀ (x_1 : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int), @OAI.NumberTheory.ABC.Witt.Jet.{0, 0} p (ec73929_6895_1_1662 B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ZMod p) (ZMod.commRing p) ec_h0 (ec73929_6895_1_1579 B K H a p ec_h0 (ec73929_6895_1_1559 B K H a x_1)) (ec73929_6895_1_1663 B K H a p) (Y x) (ec73929_6895_1_1606 B K H a p ec_h0 (Z x)) → @OAI.NumberTheory.ABC.Witt.Jet.{0, 0} p (ec73929_6895_1_1662 B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ZMod p) (ZMod.commRing p) ec_h0 (ec73929_6895_1_1595 B K H a p ec_h0 x_1) (ec73929_6895_1_1663 B K H a p) (ec73929_6895_1_1582 B K H a p ec_h0 (ec73929_6895_1_1577 B K H a p ec_h0 (ec73929_6895_1_1602 B K H a p ec_h0 (M x) (Y x))) (ec73929_6895_1_1664 B K H a p ec_h0 g x₀ ne I M Y Z hM hY hZ y x)) (ec73929_6895_1_1607 B K H a p ec_h0 (ec73929_6895_1_1665 B K H a p ec_h0 g x₀ ne I M Y Z hM hY hZ y x))))) (ec73929_6895_1_1651 B K H a p ec_h0 g x₀ ne I M Y Z hM hY hZ y x))))

omit g [Fact p.Prime] in
theorem ec73929_6895_1_1667 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (x₀ : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) (ne : @Ne.{1} (ZMod p) (@Int.cast.{0} (ZMod p) (@AddGroupWithOne.toIntCast.{0} (ZMod p) (@Ring.toAddGroupWithOne.{0} (ZMod p) (@DivisionRing.toRing.{0} (ZMod p) (@Field.toDivisionRing.{0} (ZMod p) (@ZMod.instField p ec_h0))))) (x₀ (@Option.none.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))))) (@OfNat.ofNat.{0} (ZMod p) (nat_lit 0) (@Zero.toOfNat0.{0} (ZMod p) (@MulZeroClass.toZero.{0} (ZMod p) (@instMulZeroClassOfSemiring.{0} (ZMod p) (@CommSemiring.toSemiring.{0} (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0))))))))) (I : Type) (fin : Fintype.{0} I) (M : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) (Y : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) (Z : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_733 B K H a) (ZMod p) (ec73929_6895_1_726 p ec_h0)) (hM : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1046 B K H a))) (ZMod p) (ec73929_6895_1_1036 p ec_h0) (@ec73929_6895_1_1047 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_1063 B K H a p)) (M i)) (hY : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1147 B K H a))) (ZMod p) (ec73929_6895_1_1142 p ec_h0) (@ec73929_6895_1_1151 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_1168 B K H a p)) (Y i)) (hZ : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1257 B K H a))) (ZMod p) (ec73929_6895_1_1239 p ec_h0) (@ec73929_6895_1_1254 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_1258 B K H a p)) (Z i)) (y : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1459 B K H a))) (ZMod p) (ec73929_6895_1_1441 p ec_h0) (@OAI.NumberTheory.ABC.Witt.scaledWt.{0} (ec73929_6895_1_1459 B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p (ec73929_6895_1_1457 B K H a)) (ec73929_6895_1_49 (ec73929_6895_1_50 (ec73929_6895_1_1457 B K H a (ec73929_6895_1_63 B K H a)) (ec73929_6895_1_83 B)) (ec73929_6895_1_1367 B K H a p)) (Y i)), @Eq.{1} (ZMod p) (ec73929_6895_1_1640 B K H a p ec_h0 g x₀ ne I fin M Y Z hM hY hZ y) (ec73929_6895_1_1546 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (x₀ : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) (ne : @Ne.{1} (ZMod p) (@Int.cast.{0} (ZMod p) (@AddGroupWithOne.toIntCast.{0} (ZMod p) (@Ring.toAddGroupWithOne.{0} (ZMod p) (@DivisionRing.toRing.{0} (ZMod p) (@Field.toDivisionRing.{0} (ZMod p) (@ZMod.instField p ec_h0))))) (x₀ (@Option.none.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))))) (@OfNat.ofNat.{0} (ZMod p) (nat_lit 0) (@Zero.toOfNat0.{0} (ZMod p) (@MulZeroClass.toZero.{0} (ZMod p) (@instMulZeroClassOfSemiring.{0} (ZMod p) (@CommSemiring.toSemiring.{0} (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0))))))))) (I : Type) (fin : Fintype.{0} I) (M : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) (Y : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) (Z : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_733 B K H a) (ZMod p) (ec73929_6895_1_726 p ec_h0)) (hM : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1046 B K H a))) (ZMod p) (ec73929_6895_1_1036 p ec_h0) (@ec73929_6895_1_1047 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_1063 B K H a p)) (M i)) (hY : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1147 B K H a))) (ZMod p) (ec73929_6895_1_1142 p ec_h0) (@ec73929_6895_1_1151 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_1168 B K H a p)) (Y i)) (hZ : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1257 B K H a))) (ZMod p) (ec73929_6895_1_1239 p ec_h0) (@ec73929_6895_1_1254 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_1258 B K H a p)) (Z i)) (y : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1459 B K H a))) (ZMod p) (ec73929_6895_1_1441 p ec_h0) (@OAI.NumberTheory.ABC.Witt.scaledWt.{0} (ec73929_6895_1_1459 B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p (ec73929_6895_1_1457 B K H a)) (ec73929_6895_1_49 (ec73929_6895_1_50 (ec73929_6895_1_1457 B K H a (ec73929_6895_1_63 B K H a)) (ec73929_6895_1_83 B)) (ec73929_6895_1_1367 B K H a p)) (Y i)) ↦ ec73929_6895_1_1666 B K H a p ec_h0 g x₀ ne I fin M Y Z hM hY hZ y (@Finset.sum_const_zero.{0, 0} I (ZMod p) (ec73929_6895_1_1541 I fin) (ec73929_6895_1_1542 p ec_h0))

omit g [Fact p.Prime] in
theorem ec73929_6895_1_1675 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (x₀ : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) (ne : @Ne.{1} (ZMod p) (@Int.cast.{0} (ZMod p) (@AddGroupWithOne.toIntCast.{0} (ZMod p) (@Ring.toAddGroupWithOne.{0} (ZMod p) (@DivisionRing.toRing.{0} (ZMod p) (@Field.toDivisionRing.{0} (ZMod p) (@ZMod.instField p ec_h0))))) (x₀ (@Option.none.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))))) (@OfNat.ofNat.{0} (ZMod p) (nat_lit 0) (@Zero.toOfNat0.{0} (ZMod p) (@MulZeroClass.toZero.{0} (ZMod p) (@instMulZeroClassOfSemiring.{0} (ZMod p) (@CommSemiring.toSemiring.{0} (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0))))))))) (I : Type) (fin : Fintype.{0} I) (M : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) (Y : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) (Z : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_733 B K H a) (ZMod p) (ec73929_6895_1_726 p ec_h0)) (hM : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1046 B K H a))) (ZMod p) (ec73929_6895_1_1036 p ec_h0) (@ec73929_6895_1_1047 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_1063 B K H a p)) (M i)) (hY : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1147 B K H a))) (ZMod p) (ec73929_6895_1_1142 p ec_h0) (@ec73929_6895_1_1151 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_1168 B K H a p)) (Y i)) (hZ : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1257 B K H a))) (ZMod p) (ec73929_6895_1_1239 p ec_h0) (@ec73929_6895_1_1254 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_1258 B K H a p)) (Z i)) (y : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1459 B K H a))) (ZMod p) (ec73929_6895_1_1441 p ec_h0) (@OAI.NumberTheory.ABC.Witt.scaledWt.{0} (ec73929_6895_1_1459 B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p (ec73929_6895_1_1457 B K H a)) (ec73929_6895_1_49 (ec73929_6895_1_50 (ec73929_6895_1_1457 B K H a (ec73929_6895_1_63 B K H a)) (ec73929_6895_1_83 B)) (ec73929_6895_1_1367 B K H a p)) (Y i)), @Eq.{1} (ZMod p) (ec73929_6895_1_1614 B K H a p ec_h0 x₀ (ec73929_6895_1_317 B K H a p I (ec73929_6895_1_1592 B K H a p ec_h0) (ec73929_6895_1_1541 I fin) (ec73929_6895_1_1637 B K H a p ec_h0 g x₀ ne I M Y Z hM hY hZ y))) (ec73929_6895_1_1546 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (x₀ : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) (ne : @Ne.{1} (ZMod p) (@Int.cast.{0} (ZMod p) (@AddGroupWithOne.toIntCast.{0} (ZMod p) (@Ring.toAddGroupWithOne.{0} (ZMod p) (@DivisionRing.toRing.{0} (ZMod p) (@Field.toDivisionRing.{0} (ZMod p) (@ZMod.instField p ec_h0))))) (x₀ (@Option.none.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))))) (@OfNat.ofNat.{0} (ZMod p) (nat_lit 0) (@Zero.toOfNat0.{0} (ZMod p) (@MulZeroClass.toZero.{0} (ZMod p) (@instMulZeroClassOfSemiring.{0} (ZMod p) (@CommSemiring.toSemiring.{0} (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0))))))))) (I : Type) (fin : Fintype.{0} I) (M : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) (Y : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) (Z : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_733 B K H a) (ZMod p) (ec73929_6895_1_726 p ec_h0)) (hM : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1046 B K H a))) (ZMod p) (ec73929_6895_1_1036 p ec_h0) (@ec73929_6895_1_1047 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_1063 B K H a p)) (M i)) (hY : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1147 B K H a))) (ZMod p) (ec73929_6895_1_1142 p ec_h0) (@ec73929_6895_1_1151 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_1168 B K H a p)) (Y i)) (hZ : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1257 B K H a))) (ZMod p) (ec73929_6895_1_1239 p ec_h0) (@ec73929_6895_1_1254 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_1258 B K H a p)) (Z i)) (y : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1459 B K H a))) (ZMod p) (ec73929_6895_1_1441 p ec_h0) (@OAI.NumberTheory.ABC.Witt.scaledWt.{0} (ec73929_6895_1_1459 B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p (ec73929_6895_1_1457 B K H a)) (ec73929_6895_1_49 (ec73929_6895_1_50 (ec73929_6895_1_1457 B K H a (ec73929_6895_1_63 B K H a)) (ec73929_6895_1_83 B)) (ec73929_6895_1_1367 B K H a p)) (Y i)) ↦ @ec73929_6895_1_7 p (ec73929_6895_1_1614 B K H a p ec_h0 x₀ (ec73929_6895_1_317 B K H a p I (ec73929_6895_1_1592 B K H a p ec_h0) (ec73929_6895_1_1541 I fin) (ec73929_6895_1_1637 B K H a p ec_h0 g x₀ ne I M Y Z hM hY hZ y))) (ec73929_6895_1_1640 B K H a p ec_h0 g x₀ ne I fin M Y Z hM hY hZ y) (ec73929_6895_1_1546 p ec_h0) (@map_sum.{0, 0, 0, 0} I (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_1553 B K H a) (ZMod p) (ec73929_6895_1_35 p)) (ZMod p) (ec73929_6895_1_1592 B K H a p ec_h0) (ec73929_6895_1_1542 p ec_h0) (@AlgHom.{0, 0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_1553 B K H a) (ZMod p) (ec73929_6895_1_35 p)) (ZMod p) (ec73929_6895_1_35 p) (ec73929_6895_1_143 B K H a p) (ec73929_6895_1_55 p) (ec73929_6895_1_166 B K H a p) (ec73929_6895_1_54 p)) (ec73929_6895_1_1565 B K H a p) (ec73929_6895_1_1589 B K H a p ec_h0) (ec73929_6895_1_1624 B K H a p ec_h0 x₀) (ec73929_6895_1_1636 B K H a p ec_h0 g x₀ ne I M Y Z hM hY hZ y) (ec73929_6895_1_1541 I fin)) (ec73929_6895_1_1667 B K H a p ec_h0 g x₀ ne I fin M Y Z hM hY hZ y)

omit g [Fact p.Prime] in
theorem ec73929_6895_1_1678 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (x₀ : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int), @Eq.{1} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.decode B K H a x₀) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.z₀ B K H a) → ∀ (ne : @Ne.{1} (ZMod p) (@Int.cast.{0} (ZMod p) (@AddGroupWithOne.toIntCast.{0} (ZMod p) (@Ring.toAddGroupWithOne.{0} (ZMod p) (@DivisionRing.toRing.{0} (ZMod p) (@Field.toDivisionRing.{0} (ZMod p) (@ZMod.instField p ec_h0))))) (x₀ (@Option.none.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))))) (@OfNat.ofNat.{0} (ZMod p) (nat_lit 0) (@Zero.toOfNat0.{0} (ZMod p) (@MulZeroClass.toZero.{0} (ZMod p) (@instMulZeroClassOfSemiring.{0} (ZMod p) (@CommSemiring.toSemiring.{0} (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0))))))))) (I : Type) (fin : Fintype.{0} I) (V : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0)) (M : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) (Y : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) (Z : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_733 B K H a) (ZMod p) (ec73929_6895_1_726 p ec_h0)) (hM : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1046 B K H a))) (ZMod p) (ec73929_6895_1_1036 p ec_h0) (@ec73929_6895_1_1047 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_1063 B K H a p)) (M i)) (hY : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1147 B K H a))) (ZMod p) (ec73929_6895_1_1142 p ec_h0) (@ec73929_6895_1_1151 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_1168 B K H a p)) (Y i)) (hZ : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1257 B K H a))) (ZMod p) (ec73929_6895_1_1239 p ec_h0) (@ec73929_6895_1_1254 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_1258 B K H a p)) (Z i)) (y : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1459 B K H a))) (ZMod p) (ec73929_6895_1_1441 p ec_h0) (@OAI.NumberTheory.ABC.Witt.scaledWt.{0} (ec73929_6895_1_1459 B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p (ec73929_6895_1_1457 B K H a)) (ec73929_6895_1_49 (ec73929_6895_1_50 (ec73929_6895_1_1457 B K H a (ec73929_6895_1_63 B K H a)) (ec73929_6895_1_83 B)) (ec73929_6895_1_1367 B K H a p)) (Y i)), @Eq.{1} (ZMod p) (ec73929_6895_1_1629 B K H a p ec_h0 x₀ V (ec73929_6895_1_1642 B K H a p ec_h0 g x₀ ne I fin M Y Z hM hY hZ y)) (ec73929_6895_1_1616 B K H a p ec_h0 V (ec73929_6895_1_1546 p ec_h0)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (x₀ : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) (hx : @Eq.{1} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.decode B K H a x₀) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.z₀ B K H a)) (ne : @Ne.{1} (ZMod p) (@Int.cast.{0} (ZMod p) (@AddGroupWithOne.toIntCast.{0} (ZMod p) (@Ring.toAddGroupWithOne.{0} (ZMod p) (@DivisionRing.toRing.{0} (ZMod p) (@Field.toDivisionRing.{0} (ZMod p) (@ZMod.instField p ec_h0))))) (x₀ (@Option.none.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))))) (@OfNat.ofNat.{0} (ZMod p) (nat_lit 0) (@Zero.toOfNat0.{0} (ZMod p) (@MulZeroClass.toZero.{0} (ZMod p) (@instMulZeroClassOfSemiring.{0} (ZMod p) (@CommSemiring.toSemiring.{0} (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0))))))))) (I : Type) (fin : Fintype.{0} I) (V : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0)) (M : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) (Y : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) (Z : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_733 B K H a) (ZMod p) (ec73929_6895_1_726 p ec_h0)) (hM : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1046 B K H a))) (ZMod p) (ec73929_6895_1_1036 p ec_h0) (@ec73929_6895_1_1047 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_1063 B K H a p)) (M i)) (hY : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1147 B K H a))) (ZMod p) (ec73929_6895_1_1142 p ec_h0) (@ec73929_6895_1_1151 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_1168 B K H a p)) (Y i)) (hZ : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1257 B K H a))) (ZMod p) (ec73929_6895_1_1239 p ec_h0) (@ec73929_6895_1_1254 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_1258 B K H a p)) (Z i)) (y : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1459 B K H a))) (ZMod p) (ec73929_6895_1_1441 p ec_h0) (@OAI.NumberTheory.ABC.Witt.scaledWt.{0} (ec73929_6895_1_1459 B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p (ec73929_6895_1_1457 B K H a)) (ec73929_6895_1_49 (ec73929_6895_1_50 (ec73929_6895_1_1457 B K H a (ec73929_6895_1_63 B K H a)) (ec73929_6895_1_83 B)) (ec73929_6895_1_1367 B K H a p)) (Y i)) ↦ @congr.{1, 1} (ZMod p) (ZMod p) (ec73929_6895_1_1629 B K H a p ec_h0 x₀ V) (ec73929_6895_1_1616 B K H a p ec_h0 V) (ec73929_6895_1_1642 B K H a p ec_h0 g x₀ ne I fin M Y Z hM hY hZ y) (ec73929_6895_1_1546 p ec_h0) (@ec73929_6895_1_19 p (ZMod p → ZMod p) (ec73929_6895_1_1625 B K H a p ec_h0 x₀ V) (ec73929_6895_1_1623 B K H a p ec_h0 V) (ec73929_6895_1_423 p ec_h0) (@ec73929_6895_1_7 p (ec73929_6895_1_1625 B K H a p ec_h0 x₀ V) (ec73929_6895_1_1615 B K H a p ec_h0 x₀ V) (ec73929_6895_1_1623 B K H a p ec_h0 V) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.eval_pull B K H a p ec_h0 x₀ V) (@congrFun'.{1, 1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_1553 B K H a) (ZMod p) (ec73929_6895_1_1544 p ec_h0)) (ZMod p) (ec73929_6895_1_1615 B K H a p ec_h0 x₀) (ec73929_6895_1_482 B K H a p ec_h0) (@congrArg.{1, 1} (@AlgHom.{0, 0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_1553 B K H a) (ZMod p) (ec73929_6895_1_35 p)) (ZMod p) (ec73929_6895_1_35 p) (ec73929_6895_1_147 B K H a p) (ec73929_6895_1_55 p) (ec73929_6895_1_167 B K H a p) (ec73929_6895_1_54 p)) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_1553 B K H a) (ZMod p) (ec73929_6895_1_35 p) → ZMod p) (ec73929_6895_1_156 B K H a p ec_h0 x₀) (ec73929_6895_1_152 B K H a p ec_h0) (ec73929_6895_1_212 B K H a p) (@congrArg.{1, 1} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → OAI.NumberTheory.ABC.Witt.W.{0} p (ec73929_6895_1_1553 B K H a) (ZMod p)) (@AlgHom.{0, 0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_1553 B K H a) (ZMod p) (ec73929_6895_1_35 p)) (ZMod p) (ec73929_6895_1_35 p) (ec73929_6895_1_147 B K H a p) (ec73929_6895_1_55 p) (ec73929_6895_1_167 B K H a p) (ec73929_6895_1_54 p)) (ec73929_6895_1_103 B K H a p ec_h0 x₀) (ec73929_6895_1_92 B K H a p ec_h0) (ec73929_6895_1_130 B K H a p) (@congrArg.{1, 1} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → OAI.NumberTheory.ABC.Witt.W.{0} p (ec73929_6895_1_1553 B K H a) (ZMod p)) (ec73929_6895_1_48 B K H a x₀) (ec73929_6895_1_43 B K H a) (ec73929_6895_1_1579 B K H a p ec_h0) hx))) V))) (ec73929_6895_1_1675 B K H a p ec_h0 g x₀ ne I fin M Y Z hM hY hZ y)

omit g [Fact p.Prime] in
theorem ec73929_6895_1_1679 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (x₀ : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int), @Eq.{1} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.decode B K H a x₀) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.z₀ B K H a) → ∀ (ne : @Ne.{1} (ZMod p) (@Int.cast.{0} (ZMod p) (@AddGroupWithOne.toIntCast.{0} (ZMod p) (@Ring.toAddGroupWithOne.{0} (ZMod p) (@DivisionRing.toRing.{0} (ZMod p) (@Field.toDivisionRing.{0} (ZMod p) (@ZMod.instField p ec_h0))))) (x₀ (@Option.none.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))))) (@OfNat.ofNat.{0} (ZMod p) (nat_lit 0) (@Zero.toOfNat0.{0} (ZMod p) (@MulZeroClass.toZero.{0} (ZMod p) (@instMulZeroClassOfSemiring.{0} (ZMod p) (@CommSemiring.toSemiring.{0} (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0))))))))) (I : Type) (fin : Fintype.{0} I) (V : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0)) (M : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) (Y : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) (Z : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_733 B K H a) (ZMod p) (ec73929_6895_1_726 p ec_h0)) (hM : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1046 B K H a))) (ZMod p) (ec73929_6895_1_1036 p ec_h0) (@ec73929_6895_1_1047 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_1063 B K H a p)) (M i)) (hY : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1147 B K H a))) (ZMod p) (ec73929_6895_1_1142 p ec_h0) (@ec73929_6895_1_1151 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_1168 B K H a p)) (Y i)) (hZ : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1257 B K H a))) (ZMod p) (ec73929_6895_1_1239 p ec_h0) (@ec73929_6895_1_1254 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_1258 B K H a p)) (Z i)) (y : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1459 B K H a))) (ZMod p) (ec73929_6895_1_1441 p ec_h0) (@OAI.NumberTheory.ABC.Witt.scaledWt.{0} (ec73929_6895_1_1459 B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p (ec73929_6895_1_1457 B K H a)) (ec73929_6895_1_49 (ec73929_6895_1_50 (ec73929_6895_1_1457 B K H a (ec73929_6895_1_63 B K H a)) (ec73929_6895_1_83 B)) (ec73929_6895_1_1367 B K H a p)) (Y i)), @Eq.{1} (ZMod p) (ec73929_6895_1_1616 B K H a p ec_h0 V (ec73929_6895_1_1546 p ec_h0)) (ec73929_6895_1_1623 B K H a p ec_h0 V) → @Eq.{1} (ZMod p) (ec73929_6895_1_1646 B K H a p ec_h0 g x₀ ne I fin V M Y Z hM hY hZ y) (ec73929_6895_1_1623 B K H a p ec_h0 V) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (x₀ : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) (hx : @Eq.{1} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.decode B K H a x₀) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.z₀ B K H a)) (ne : @Ne.{1} (ZMod p) (@Int.cast.{0} (ZMod p) (@AddGroupWithOne.toIntCast.{0} (ZMod p) (@Ring.toAddGroupWithOne.{0} (ZMod p) (@DivisionRing.toRing.{0} (ZMod p) (@Field.toDivisionRing.{0} (ZMod p) (@ZMod.instField p ec_h0))))) (x₀ (@Option.none.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))))) (@OfNat.ofNat.{0} (ZMod p) (nat_lit 0) (@Zero.toOfNat0.{0} (ZMod p) (@MulZeroClass.toZero.{0} (ZMod p) (@instMulZeroClassOfSemiring.{0} (ZMod p) (@CommSemiring.toSemiring.{0} (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0))))))))) (I : Type) (fin : Fintype.{0} I) (V : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0)) (M : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) (Y : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) (Z : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_733 B K H a) (ZMod p) (ec73929_6895_1_726 p ec_h0)) (hM : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1046 B K H a))) (ZMod p) (ec73929_6895_1_1036 p ec_h0) (@ec73929_6895_1_1047 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_1063 B K H a p)) (M i)) (hY : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1147 B K H a))) (ZMod p) (ec73929_6895_1_1142 p ec_h0) (@ec73929_6895_1_1151 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_1168 B K H a p)) (Y i)) (hZ : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1257 B K H a))) (ZMod p) (ec73929_6895_1_1239 p ec_h0) (@ec73929_6895_1_1254 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_1258 B K H a p)) (Z i)) (y : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1459 B K H a))) (ZMod p) (ec73929_6895_1_1441 p ec_h0) (@OAI.NumberTheory.ABC.Witt.scaledWt.{0} (ec73929_6895_1_1459 B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p (ec73929_6895_1_1457 B K H a)) (ec73929_6895_1_49 (ec73929_6895_1_50 (ec73929_6895_1_1457 B K H a (ec73929_6895_1_63 B K H a)) (ec73929_6895_1_83 B)) (ec73929_6895_1_1367 B K H a p)) (Y i)) ↦ @ec73929_6895_1_7 p (ec73929_6895_1_1646 B K H a p ec_h0 g x₀ ne I fin V M Y Z hM hY hZ y) (ec73929_6895_1_1616 B K H a p ec_h0 V (ec73929_6895_1_1546 p ec_h0)) (ec73929_6895_1_1623 B K H a p ec_h0 V) (ec73929_6895_1_1678 B K H a p ec_h0 g x₀ hx ne I fin V M Y Z hM hY hZ y)

omit g [Fact p.Prime] in
theorem ec73929_6895_1_1680 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (x₀ : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int), @Eq.{1} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.decode B K H a x₀) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.z₀ B K H a) → ∀ (ne : @Ne.{1} (ZMod p) (@Int.cast.{0} (ZMod p) (@AddGroupWithOne.toIntCast.{0} (ZMod p) (@Ring.toAddGroupWithOne.{0} (ZMod p) (@DivisionRing.toRing.{0} (ZMod p) (@Field.toDivisionRing.{0} (ZMod p) (@ZMod.instField p ec_h0))))) (x₀ (@Option.none.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))))) (@OfNat.ofNat.{0} (ZMod p) (nat_lit 0) (@Zero.toOfNat0.{0} (ZMod p) (@MulZeroClass.toZero.{0} (ZMod p) (@instMulZeroClassOfSemiring.{0} (ZMod p) (@CommSemiring.toSemiring.{0} (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0))))))))) (I : Type) (fin : Fintype.{0} I) (V : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0)) (M : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) (Y : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) (Z : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_733 B K H a) (ZMod p) (ec73929_6895_1_726 p ec_h0)) (hM : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1046 B K H a))) (ZMod p) (ec73929_6895_1_1036 p ec_h0) (@ec73929_6895_1_1047 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_1063 B K H a p)) (M i)) (hY : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1147 B K H a))) (ZMod p) (ec73929_6895_1_1142 p ec_h0) (@ec73929_6895_1_1151 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_1168 B K H a p)) (Y i)) (hZ : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1257 B K H a))) (ZMod p) (ec73929_6895_1_1239 p ec_h0) (@ec73929_6895_1_1254 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_1258 B K H a p)) (Z i)) (y : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1459 B K H a))) (ZMod p) (ec73929_6895_1_1441 p ec_h0) (@OAI.NumberTheory.ABC.Witt.scaledWt.{0} (ec73929_6895_1_1459 B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p (ec73929_6895_1_1457 B K H a)) (ec73929_6895_1_49 (ec73929_6895_1_50 (ec73929_6895_1_1457 B K H a (ec73929_6895_1_63 B K H a)) (ec73929_6895_1_83 B)) (ec73929_6895_1_1367 B K H a p)) (Y i)), @Eq.{1} (ZMod p) (ec73929_6895_1_1646 B K H a p ec_h0 g x₀ ne I fin V M Y Z hM hY hZ y) (ec73929_6895_1_1623 B K H a p ec_h0 V) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (x₀ : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) (hx : @Eq.{1} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.decode B K H a x₀) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.z₀ B K H a)) (ne : @Ne.{1} (ZMod p) (@Int.cast.{0} (ZMod p) (@AddGroupWithOne.toIntCast.{0} (ZMod p) (@Ring.toAddGroupWithOne.{0} (ZMod p) (@DivisionRing.toRing.{0} (ZMod p) (@Field.toDivisionRing.{0} (ZMod p) (@ZMod.instField p ec_h0))))) (x₀ (@Option.none.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))))) (@OfNat.ofNat.{0} (ZMod p) (nat_lit 0) (@Zero.toOfNat0.{0} (ZMod p) (@MulZeroClass.toZero.{0} (ZMod p) (@instMulZeroClassOfSemiring.{0} (ZMod p) (@CommSemiring.toSemiring.{0} (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0))))))))) (I : Type) (fin : Fintype.{0} I) (V : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0)) (M : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) (Y : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) (Z : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_733 B K H a) (ZMod p) (ec73929_6895_1_726 p ec_h0)) (hM : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1046 B K H a))) (ZMod p) (ec73929_6895_1_1036 p ec_h0) (@ec73929_6895_1_1047 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_1063 B K H a p)) (M i)) (hY : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1147 B K H a))) (ZMod p) (ec73929_6895_1_1142 p ec_h0) (@ec73929_6895_1_1151 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_1168 B K H a p)) (Y i)) (hZ : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1257 B K H a))) (ZMod p) (ec73929_6895_1_1239 p ec_h0) (@ec73929_6895_1_1254 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_1258 B K H a p)) (Z i)) (y : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1459 B K H a))) (ZMod p) (ec73929_6895_1_1441 p ec_h0) (@OAI.NumberTheory.ABC.Witt.scaledWt.{0} (ec73929_6895_1_1459 B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p (ec73929_6895_1_1457 B K H a)) (ec73929_6895_1_49 (ec73929_6895_1_50 (ec73929_6895_1_1457 B K H a (ec73929_6895_1_63 B K H a)) (ec73929_6895_1_83 B)) (ec73929_6895_1_1367 B K H a p)) (Y i)) ↦ ec73929_6895_1_1679 B K H a p ec_h0 g x₀ hx ne I fin V M Y Z hM hY hZ y (@sub_zero.{0} (ZMod p) (@SubtractionMonoid.toSubNegZeroMonoid.{0} (ZMod p) (ec73929_6895_1_1551 p ec_h0)) (ec73929_6895_1_1623 B K H a p ec_h0 V))

omit g [Fact p.Prime] in
theorem ec73929_6895_1_1681 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (x₀ : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int), @Eq.{1} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.decode B K H a x₀) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.z₀ B K H a) → ∀ (ne : @Ne.{1} (ZMod p) (@Int.cast.{0} (ZMod p) (@AddGroupWithOne.toIntCast.{0} (ZMod p) (@Ring.toAddGroupWithOne.{0} (ZMod p) (@DivisionRing.toRing.{0} (ZMod p) (@Field.toDivisionRing.{0} (ZMod p) (@ZMod.instField p ec_h0))))) (x₀ (@Option.none.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))))) (@OfNat.ofNat.{0} (ZMod p) (nat_lit 0) (@Zero.toOfNat0.{0} (ZMod p) (@MulZeroClass.toZero.{0} (ZMod p) (@instMulZeroClassOfSemiring.{0} (ZMod p) (@CommSemiring.toSemiring.{0} (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0))))))))) (I : Type) (fin : Fintype.{0} I) (V : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0)) (M : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) (Y : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) (Z : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_733 B K H a) (ZMod p) (ec73929_6895_1_726 p ec_h0)) (hM : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1046 B K H a))) (ZMod p) (ec73929_6895_1_1036 p ec_h0) (@ec73929_6895_1_1047 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_1063 B K H a p)) (M i)) (hY : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1147 B K H a))) (ZMod p) (ec73929_6895_1_1142 p ec_h0) (@ec73929_6895_1_1151 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_1168 B K H a p)) (Y i)) (hZ : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1257 B K H a))) (ZMod p) (ec73929_6895_1_1239 p ec_h0) (@ec73929_6895_1_1254 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_1258 B K H a p)) (Z i)) (y : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1459 B K H a))) (ZMod p) (ec73929_6895_1_1441 p ec_h0) (@OAI.NumberTheory.ABC.Witt.scaledWt.{0} (ec73929_6895_1_1459 B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p (ec73929_6895_1_1457 B K H a)) (ec73929_6895_1_49 (ec73929_6895_1_50 (ec73929_6895_1_1457 B K H a (ec73929_6895_1_63 B K H a)) (ec73929_6895_1_83 B)) (ec73929_6895_1_1367 B K H a p)) (Y i)), @Eq.{1} (ZMod p) (ec73929_6895_1_1614 B K H a p ec_h0 x₀ (ec73929_6895_1_1605 B K H a p ec_h0 (ec73929_6895_1_1613 B K H a p ec_h0 V) (ec73929_6895_1_1639 B K H a p ec_h0 g x₀ ne I fin M Y Z hM hY hZ y))) (ec73929_6895_1_1623 B K H a p ec_h0 V) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (x₀ : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) (hx : @Eq.{1} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.decode B K H a x₀) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.z₀ B K H a)) (ne : @Ne.{1} (ZMod p) (@Int.cast.{0} (ZMod p) (@AddGroupWithOne.toIntCast.{0} (ZMod p) (@Ring.toAddGroupWithOne.{0} (ZMod p) (@DivisionRing.toRing.{0} (ZMod p) (@Field.toDivisionRing.{0} (ZMod p) (@ZMod.instField p ec_h0))))) (x₀ (@Option.none.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))))) (@OfNat.ofNat.{0} (ZMod p) (nat_lit 0) (@Zero.toOfNat0.{0} (ZMod p) (@MulZeroClass.toZero.{0} (ZMod p) (@instMulZeroClassOfSemiring.{0} (ZMod p) (@CommSemiring.toSemiring.{0} (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0))))))))) (I : Type) (fin : Fintype.{0} I) (V : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0)) (M : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) (Y : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) (Z : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_733 B K H a) (ZMod p) (ec73929_6895_1_726 p ec_h0)) (hM : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1046 B K H a))) (ZMod p) (ec73929_6895_1_1036 p ec_h0) (@ec73929_6895_1_1047 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_1063 B K H a p)) (M i)) (hY : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1147 B K H a))) (ZMod p) (ec73929_6895_1_1142 p ec_h0) (@ec73929_6895_1_1151 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_1168 B K H a p)) (Y i)) (hZ : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1257 B K H a))) (ZMod p) (ec73929_6895_1_1239 p ec_h0) (@ec73929_6895_1_1254 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_1258 B K H a p)) (Z i)) (y : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1459 B K H a))) (ZMod p) (ec73929_6895_1_1441 p ec_h0) (@OAI.NumberTheory.ABC.Witt.scaledWt.{0} (ec73929_6895_1_1459 B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p (ec73929_6895_1_1457 B K H a)) (ec73929_6895_1_49 (ec73929_6895_1_50 (ec73929_6895_1_1457 B K H a (ec73929_6895_1_63 B K H a)) (ec73929_6895_1_83 B)) (ec73929_6895_1_1367 B K H a p)) (Y i)) ↦ @ec73929_6895_1_7 p (ec73929_6895_1_1614 B K H a p ec_h0 x₀ (ec73929_6895_1_1605 B K H a p ec_h0 (ec73929_6895_1_1613 B K H a p ec_h0 V) (ec73929_6895_1_1639 B K H a p ec_h0 g x₀ ne I fin M Y Z hM hY hZ y))) (ec73929_6895_1_1646 B K H a p ec_h0 g x₀ ne I fin V M Y Z hM hY hZ y) (ec73929_6895_1_1623 B K H a p ec_h0 V) (@map_sub.{0, 0, 0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_1553 B K H a) (ZMod p) (ec73929_6895_1_35 p)) (ZMod p) (@AlgHom.{0, 0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_1553 B K H a) (ZMod p) (ec73929_6895_1_35 p)) (ZMod p) (ec73929_6895_1_35 p) (ec73929_6895_1_143 B K H a p) (ec73929_6895_1_55 p) (ec73929_6895_1_166 B K H a p) (ec73929_6895_1_54 p)) (ec73929_6895_1_1565 B K H a p) (ec73929_6895_1_186 B K H a p ec_h0) (ec73929_6895_1_1551 p ec_h0) (ec73929_6895_1_1589 B K H a p ec_h0) (ec73929_6895_1_1624 B K H a p ec_h0 x₀) (ec73929_6895_1_1613 B K H a p ec_h0 V) (ec73929_6895_1_1639 B K H a p ec_h0 g x₀ ne I fin M Y Z hM hY hZ y)) (ec73929_6895_1_1680 B K H a p ec_h0 g x₀ hx ne I fin V M Y Z hM hY hZ y)

omit g [Fact p.Prime] in
theorem ec73929_6895_1_1682 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (x₀ : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int), @Eq.{1} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.decode B K H a x₀) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.z₀ B K H a) → ∀ (ne : @Ne.{1} (ZMod p) (@Int.cast.{0} (ZMod p) (@AddGroupWithOne.toIntCast.{0} (ZMod p) (@Ring.toAddGroupWithOne.{0} (ZMod p) (@DivisionRing.toRing.{0} (ZMod p) (@Field.toDivisionRing.{0} (ZMod p) (@ZMod.instField p ec_h0))))) (x₀ (@Option.none.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))))) (@OfNat.ofNat.{0} (ZMod p) (nat_lit 0) (@Zero.toOfNat0.{0} (ZMod p) (@MulZeroClass.toZero.{0} (ZMod p) (@instMulZeroClassOfSemiring.{0} (ZMod p) (@CommSemiring.toSemiring.{0} (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0))))))))) (I : Type) (fin : Fintype.{0} I) (V : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0)) (M : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) (Y : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) (Z : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_733 B K H a) (ZMod p) (ec73929_6895_1_726 p ec_h0)) (hM : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1046 B K H a))) (ZMod p) (ec73929_6895_1_1036 p ec_h0) (@ec73929_6895_1_1047 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_1063 B K H a p)) (M i)) (hY : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1147 B K H a))) (ZMod p) (ec73929_6895_1_1142 p ec_h0) (@ec73929_6895_1_1151 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_1168 B K H a p)) (Y i)) (hZ : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1257 B K H a))) (ZMod p) (ec73929_6895_1_1239 p ec_h0) (@ec73929_6895_1_1254 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_1258 B K H a p)) (Z i)) (y : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1459 B K H a))) (ZMod p) (ec73929_6895_1_1441 p ec_h0) (@OAI.NumberTheory.ABC.Witt.scaledWt.{0} (ec73929_6895_1_1459 B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p (ec73929_6895_1_1457 B K H a)) (ec73929_6895_1_49 (ec73929_6895_1_50 (ec73929_6895_1_1457 B K H a (ec73929_6895_1_63 B K H a)) (ec73929_6895_1_83 B)) (ec73929_6895_1_1367 B K H a p)) (Y i)), @Eq.{1} (ZMod p → Prop) (@Ne.{1} (ZMod p) (ec73929_6895_1_1645 B K H a p ec_h0 g x₀ ne I fin V M Y Z hM hY hZ y)) (@Ne.{1} (ZMod p) (ec73929_6895_1_1623 B K H a p ec_h0 V)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (x₀ : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) (hx : @Eq.{1} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.decode B K H a x₀) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.z₀ B K H a)) (ne : @Ne.{1} (ZMod p) (@Int.cast.{0} (ZMod p) (@AddGroupWithOne.toIntCast.{0} (ZMod p) (@Ring.toAddGroupWithOne.{0} (ZMod p) (@DivisionRing.toRing.{0} (ZMod p) (@Field.toDivisionRing.{0} (ZMod p) (@ZMod.instField p ec_h0))))) (x₀ (@Option.none.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))))) (@OfNat.ofNat.{0} (ZMod p) (nat_lit 0) (@Zero.toOfNat0.{0} (ZMod p) (@MulZeroClass.toZero.{0} (ZMod p) (@instMulZeroClassOfSemiring.{0} (ZMod p) (@CommSemiring.toSemiring.{0} (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0))))))))) (I : Type) (fin : Fintype.{0} I) (V : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0)) (M : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) (Y : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) (Z : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_733 B K H a) (ZMod p) (ec73929_6895_1_726 p ec_h0)) (hM : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1046 B K H a))) (ZMod p) (ec73929_6895_1_1036 p ec_h0) (@ec73929_6895_1_1047 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_1063 B K H a p)) (M i)) (hY : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1147 B K H a))) (ZMod p) (ec73929_6895_1_1142 p ec_h0) (@ec73929_6895_1_1151 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_1168 B K H a p)) (Y i)) (hZ : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1257 B K H a))) (ZMod p) (ec73929_6895_1_1239 p ec_h0) (@ec73929_6895_1_1254 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_1258 B K H a p)) (Z i)) (y : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1459 B K H a))) (ZMod p) (ec73929_6895_1_1441 p ec_h0) (@OAI.NumberTheory.ABC.Witt.scaledWt.{0} (ec73929_6895_1_1459 B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p (ec73929_6895_1_1457 B K H a)) (ec73929_6895_1_49 (ec73929_6895_1_50 (ec73929_6895_1_1457 B K H a (ec73929_6895_1_63 B K H a)) (ec73929_6895_1_83 B)) (ec73929_6895_1_1367 B K H a p)) (Y i)) ↦ @ec73929_6895_1_19 p (ZMod p → Prop) (ec73929_6895_1_1645 B K H a p ec_h0 g x₀ ne I fin V M Y Z hM hY hZ y) (ec73929_6895_1_1623 B K H a p ec_h0 V) (@Ne.{1} (ZMod p)) (ec73929_6895_1_1681 B K H a p ec_h0 g x₀ hx ne I fin V M Y Z hM hY hZ y)

omit g [Fact p.Prime] in
theorem ec73929_6895_1_1683 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (x₀ : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int), @Eq.{1} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.decode B K H a x₀) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.z₀ B K H a) → ∀ (ne : @Ne.{1} (ZMod p) (@Int.cast.{0} (ZMod p) (@AddGroupWithOne.toIntCast.{0} (ZMod p) (@Ring.toAddGroupWithOne.{0} (ZMod p) (@DivisionRing.toRing.{0} (ZMod p) (@Field.toDivisionRing.{0} (ZMod p) (@ZMod.instField p ec_h0))))) (x₀ (@Option.none.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))))) (@OfNat.ofNat.{0} (ZMod p) (nat_lit 0) (@Zero.toOfNat0.{0} (ZMod p) (@MulZeroClass.toZero.{0} (ZMod p) (@instMulZeroClassOfSemiring.{0} (ZMod p) (@CommSemiring.toSemiring.{0} (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0))))))))) (I : Type) (fin : Fintype.{0} I) (V : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0)) (M : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) (Y : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) (Z : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_733 B K H a) (ZMod p) (ec73929_6895_1_726 p ec_h0)) (hM : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1046 B K H a))) (ZMod p) (ec73929_6895_1_1036 p ec_h0) (@ec73929_6895_1_1047 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_1063 B K H a p)) (M i)) (hY : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1147 B K H a))) (ZMod p) (ec73929_6895_1_1142 p ec_h0) (@ec73929_6895_1_1151 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_1168 B K H a p)) (Y i)) (hZ : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1257 B K H a))) (ZMod p) (ec73929_6895_1_1239 p ec_h0) (@ec73929_6895_1_1254 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_1258 B K H a p)) (Z i)) (y : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1459 B K H a))) (ZMod p) (ec73929_6895_1_1441 p ec_h0) (@OAI.NumberTheory.ABC.Witt.scaledWt.{0} (ec73929_6895_1_1459 B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p (ec73929_6895_1_1457 B K H a)) (ec73929_6895_1_49 (ec73929_6895_1_50 (ec73929_6895_1_1457 B K H a (ec73929_6895_1_63 B K H a)) (ec73929_6895_1_83 B)) (ec73929_6895_1_1367 B K H a p)) (Y i)) (a_1 : ZMod p), @Eq.{1} Prop (@Ne.{1} (ZMod p) (ec73929_6895_1_1645 B K H a p ec_h0 g x₀ ne I fin V M Y Z hM hY hZ y) a_1) (@Ne.{1} (ZMod p) (ec73929_6895_1_1623 B K H a p ec_h0 V) a_1) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (x₀ : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) (hx : @Eq.{1} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.decode B K H a x₀) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.z₀ B K H a)) (ne : @Ne.{1} (ZMod p) (@Int.cast.{0} (ZMod p) (@AddGroupWithOne.toIntCast.{0} (ZMod p) (@Ring.toAddGroupWithOne.{0} (ZMod p) (@DivisionRing.toRing.{0} (ZMod p) (@Field.toDivisionRing.{0} (ZMod p) (@ZMod.instField p ec_h0))))) (x₀ (@Option.none.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))))) (@OfNat.ofNat.{0} (ZMod p) (nat_lit 0) (@Zero.toOfNat0.{0} (ZMod p) (@MulZeroClass.toZero.{0} (ZMod p) (@instMulZeroClassOfSemiring.{0} (ZMod p) (@CommSemiring.toSemiring.{0} (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0))))))))) (I : Type) (fin : Fintype.{0} I) (V : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0)) (M : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) (Y : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) (Z : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_733 B K H a) (ZMod p) (ec73929_6895_1_726 p ec_h0)) (hM : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1046 B K H a))) (ZMod p) (ec73929_6895_1_1036 p ec_h0) (@ec73929_6895_1_1047 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_1063 B K H a p)) (M i)) (hY : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1147 B K H a))) (ZMod p) (ec73929_6895_1_1142 p ec_h0) (@ec73929_6895_1_1151 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_1168 B K H a p)) (Y i)) (hZ : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1257 B K H a))) (ZMod p) (ec73929_6895_1_1239 p ec_h0) (@ec73929_6895_1_1254 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_1258 B K H a p)) (Z i)) (y : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1459 B K H a))) (ZMod p) (ec73929_6895_1_1441 p ec_h0) (@OAI.NumberTheory.ABC.Witt.scaledWt.{0} (ec73929_6895_1_1459 B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p (ec73929_6895_1_1457 B K H a)) (ec73929_6895_1_49 (ec73929_6895_1_50 (ec73929_6895_1_1457 B K H a (ec73929_6895_1_63 B K H a)) (ec73929_6895_1_83 B)) (ec73929_6895_1_1367 B K H a p)) (Y i)) ↦ @congrFun'.{1, 1} (ZMod p) Prop (@Ne.{1} (ZMod p) (ec73929_6895_1_1645 B K H a p ec_h0 g x₀ ne I fin V M Y Z hM hY hZ y)) (@Ne.{1} (ZMod p) (ec73929_6895_1_1623 B K H a p ec_h0 V)) (ec73929_6895_1_1682 B K H a p ec_h0 g x₀ hx ne I fin V M Y Z hM hY hZ y)

omit g [Fact p.Prime] in
theorem ec73929_6895_1_1684 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (x₀ : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int), @Eq.{1} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.decode B K H a x₀) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.z₀ B K H a) → ∀ (ne : @Ne.{1} (ZMod p) (@Int.cast.{0} (ZMod p) (@AddGroupWithOne.toIntCast.{0} (ZMod p) (@Ring.toAddGroupWithOne.{0} (ZMod p) (@DivisionRing.toRing.{0} (ZMod p) (@Field.toDivisionRing.{0} (ZMod p) (@ZMod.instField p ec_h0))))) (x₀ (@Option.none.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))))) (@OfNat.ofNat.{0} (ZMod p) (nat_lit 0) (@Zero.toOfNat0.{0} (ZMod p) (@MulZeroClass.toZero.{0} (ZMod p) (@instMulZeroClassOfSemiring.{0} (ZMod p) (@CommSemiring.toSemiring.{0} (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0))))))))) (I : Type) (fin : Fintype.{0} I) (V : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0)) (M : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) (Y : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) (Z : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_733 B K H a) (ZMod p) (ec73929_6895_1_726 p ec_h0)) (hM : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1046 B K H a))) (ZMod p) (ec73929_6895_1_1036 p ec_h0) (@ec73929_6895_1_1047 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_1063 B K H a p)) (M i)) (hY : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1147 B K H a))) (ZMod p) (ec73929_6895_1_1142 p ec_h0) (@ec73929_6895_1_1151 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_1168 B K H a p)) (Y i)) (hZ : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1257 B K H a))) (ZMod p) (ec73929_6895_1_1239 p ec_h0) (@ec73929_6895_1_1254 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_1258 B K H a p)) (Z i)) (y : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1459 B K H a))) (ZMod p) (ec73929_6895_1_1441 p ec_h0) (@OAI.NumberTheory.ABC.Witt.scaledWt.{0} (ec73929_6895_1_1459 B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p (ec73929_6895_1_1457 B K H a)) (ec73929_6895_1_49 (ec73929_6895_1_50 (ec73929_6895_1_1457 B K H a (ec73929_6895_1_63 B K H a)) (ec73929_6895_1_83 B)) (ec73929_6895_1_1367 B K H a p)) (Y i)), @Eq.{1} Prop (@Ne.{1} (ZMod p) (ec73929_6895_1_1645 B K H a p ec_h0 g x₀ ne I fin V M Y Z hM hY hZ y) (ec73929_6895_1_1549 p ec_h0)) (@Ne.{1} (ZMod p) (ec73929_6895_1_1623 B K H a p ec_h0 V) (ec73929_6895_1_1549 p ec_h0)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (x₀ : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) (hx : @Eq.{1} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.decode B K H a x₀) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.z₀ B K H a)) (ne : @Ne.{1} (ZMod p) (@Int.cast.{0} (ZMod p) (@AddGroupWithOne.toIntCast.{0} (ZMod p) (@Ring.toAddGroupWithOne.{0} (ZMod p) (@DivisionRing.toRing.{0} (ZMod p) (@Field.toDivisionRing.{0} (ZMod p) (@ZMod.instField p ec_h0))))) (x₀ (@Option.none.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))))) (@OfNat.ofNat.{0} (ZMod p) (nat_lit 0) (@Zero.toOfNat0.{0} (ZMod p) (@MulZeroClass.toZero.{0} (ZMod p) (@instMulZeroClassOfSemiring.{0} (ZMod p) (@CommSemiring.toSemiring.{0} (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0))))))))) (I : Type) (fin : Fintype.{0} I) (V : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0)) (M : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) (Y : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) (Z : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_733 B K H a) (ZMod p) (ec73929_6895_1_726 p ec_h0)) (hM : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1046 B K H a))) (ZMod p) (ec73929_6895_1_1036 p ec_h0) (@ec73929_6895_1_1047 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_1063 B K H a p)) (M i)) (hY : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1147 B K H a))) (ZMod p) (ec73929_6895_1_1142 p ec_h0) (@ec73929_6895_1_1151 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_1168 B K H a p)) (Y i)) (hZ : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1257 B K H a))) (ZMod p) (ec73929_6895_1_1239 p ec_h0) (@ec73929_6895_1_1254 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_1258 B K H a p)) (Z i)) (y : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1459 B K H a))) (ZMod p) (ec73929_6895_1_1441 p ec_h0) (@OAI.NumberTheory.ABC.Witt.scaledWt.{0} (ec73929_6895_1_1459 B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p (ec73929_6895_1_1457 B K H a)) (ec73929_6895_1_49 (ec73929_6895_1_50 (ec73929_6895_1_1457 B K H a (ec73929_6895_1_63 B K H a)) (ec73929_6895_1_83 B)) (ec73929_6895_1_1367 B K H a p)) (Y i)) ↦ ec73929_6895_1_1683 B K H a p ec_h0 g x₀ hx ne I fin V M Y Z hM hY hZ y (ec73929_6895_1_1549 p ec_h0)

omit g [Fact p.Prime] in
theorem ec73929_6895_1_1685 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (x₀ : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int), @Eq.{1} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.decode B K H a x₀) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.z₀ B K H a) → ∀ (ne : @Ne.{1} (ZMod p) (@Int.cast.{0} (ZMod p) (@AddGroupWithOne.toIntCast.{0} (ZMod p) (@Ring.toAddGroupWithOne.{0} (ZMod p) (@DivisionRing.toRing.{0} (ZMod p) (@Field.toDivisionRing.{0} (ZMod p) (@ZMod.instField p ec_h0))))) (x₀ (@Option.none.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))))) (@OfNat.ofNat.{0} (ZMod p) (nat_lit 0) (@Zero.toOfNat0.{0} (ZMod p) (@MulZeroClass.toZero.{0} (ZMod p) (@instMulZeroClassOfSemiring.{0} (ZMod p) (@CommSemiring.toSemiring.{0} (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0))))))))) (I : Type) (fin : Fintype.{0} I) (V : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0)) (M : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) (Y : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) (Z : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_733 B K H a) (ZMod p) (ec73929_6895_1_726 p ec_h0)) (hM : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1046 B K H a))) (ZMod p) (ec73929_6895_1_1036 p ec_h0) (@ec73929_6895_1_1047 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_1063 B K H a p)) (M i)) (hY : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1147 B K H a))) (ZMod p) (ec73929_6895_1_1142 p ec_h0) (@ec73929_6895_1_1151 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_1168 B K H a p)) (Y i)) (hZ : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1257 B K H a))) (ZMod p) (ec73929_6895_1_1239 p ec_h0) (@ec73929_6895_1_1254 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_1258 B K H a p)) (Z i)) (y : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1459 B K H a))) (ZMod p) (ec73929_6895_1_1441 p ec_h0) (@OAI.NumberTheory.ABC.Witt.scaledWt.{0} (ec73929_6895_1_1459 B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p (ec73929_6895_1_1457 B K H a)) (ec73929_6895_1_49 (ec73929_6895_1_50 (ec73929_6895_1_1457 B K H a (ec73929_6895_1_63 B K H a)) (ec73929_6895_1_83 B)) (ec73929_6895_1_1367 B K H a p)) (Y i)), @Eq.{1} Prop (@Ne.{1} (ZMod p) (ec73929_6895_1_1645 B K H a p ec_h0 g x₀ ne I fin V M Y Z hM hY hZ y) (ec73929_6895_1_1549 p ec_h0)) (@Ne.{1} (ZMod p) (ec73929_6895_1_1623 B K H a p ec_h0 V) (ec73929_6895_1_1549 p ec_h0)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (x₀ : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) (hx : @Eq.{1} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.decode B K H a x₀) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.z₀ B K H a)) (ne : @Ne.{1} (ZMod p) (@Int.cast.{0} (ZMod p) (@AddGroupWithOne.toIntCast.{0} (ZMod p) (@Ring.toAddGroupWithOne.{0} (ZMod p) (@DivisionRing.toRing.{0} (ZMod p) (@Field.toDivisionRing.{0} (ZMod p) (@ZMod.instField p ec_h0))))) (x₀ (@Option.none.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))))) (@OfNat.ofNat.{0} (ZMod p) (nat_lit 0) (@Zero.toOfNat0.{0} (ZMod p) (@MulZeroClass.toZero.{0} (ZMod p) (@instMulZeroClassOfSemiring.{0} (ZMod p) (@CommSemiring.toSemiring.{0} (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0))))))))) (I : Type) (fin : Fintype.{0} I) (V : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0)) (M : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) (Y : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) (Z : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_733 B K H a) (ZMod p) (ec73929_6895_1_726 p ec_h0)) (hM : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1046 B K H a))) (ZMod p) (ec73929_6895_1_1036 p ec_h0) (@ec73929_6895_1_1047 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_1063 B K H a p)) (M i)) (hY : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1147 B K H a))) (ZMod p) (ec73929_6895_1_1142 p ec_h0) (@ec73929_6895_1_1151 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_1168 B K H a p)) (Y i)) (hZ : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1257 B K H a))) (ZMod p) (ec73929_6895_1_1239 p ec_h0) (@ec73929_6895_1_1254 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_1258 B K H a p)) (Z i)) (y : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1459 B K H a))) (ZMod p) (ec73929_6895_1_1441 p ec_h0) (@OAI.NumberTheory.ABC.Witt.scaledWt.{0} (ec73929_6895_1_1459 B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p (ec73929_6895_1_1457 B K H a)) (ec73929_6895_1_49 (ec73929_6895_1_50 (ec73929_6895_1_1457 B K H a (ec73929_6895_1_63 B K H a)) (ec73929_6895_1_83 B)) (ec73929_6895_1_1367 B K H a p)) (Y i)) ↦ @id.{0} (@Eq.{1} Prop (@Ne.{1} (ZMod p) (ec73929_6895_1_1645 B K H a p ec_h0 g x₀ ne I fin V M Y Z hM hY hZ y) (ec73929_6895_1_1549 p ec_h0)) (@Ne.{1} (ZMod p) (ec73929_6895_1_1623 B K H a p ec_h0 V) (ec73929_6895_1_1549 p ec_h0))) (ec73929_6895_1_1684 B K H a p ec_h0 g x₀ hx ne I fin V M Y Z hM hY hZ y)

omit g [Fact p.Prime] in
theorem ec73929_6895_1_1686 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (x₀ : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int), @Eq.{1} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.decode B K H a x₀) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.z₀ B K H a) → ∀ (ne : @Ne.{1} (ZMod p) (@Int.cast.{0} (ZMod p) (@AddGroupWithOne.toIntCast.{0} (ZMod p) (@Ring.toAddGroupWithOne.{0} (ZMod p) (@DivisionRing.toRing.{0} (ZMod p) (@Field.toDivisionRing.{0} (ZMod p) (@ZMod.instField p ec_h0))))) (x₀ (@Option.none.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))))) (@OfNat.ofNat.{0} (ZMod p) (nat_lit 0) (@Zero.toOfNat0.{0} (ZMod p) (@MulZeroClass.toZero.{0} (ZMod p) (@instMulZeroClassOfSemiring.{0} (ZMod p) (@CommSemiring.toSemiring.{0} (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0))))))))) (I : Type) (fin : Fintype.{0} I) (V : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0)) (M : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) (Y : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) (Z : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_733 B K H a) (ZMod p) (ec73929_6895_1_726 p ec_h0)) (hM : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1046 B K H a))) (ZMod p) (ec73929_6895_1_1036 p ec_h0) (@ec73929_6895_1_1047 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_1063 B K H a p)) (M i)) (hY : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1147 B K H a))) (ZMod p) (ec73929_6895_1_1142 p ec_h0) (@ec73929_6895_1_1151 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_1168 B K H a p)) (Y i)) (hZ : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1257 B K H a))) (ZMod p) (ec73929_6895_1_1239 p ec_h0) (@ec73929_6895_1_1254 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_1258 B K H a p)) (Z i)) (y : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1459 B K H a))) (ZMod p) (ec73929_6895_1_1441 p ec_h0) (@OAI.NumberTheory.ABC.Witt.scaledWt.{0} (ec73929_6895_1_1459 B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p (ec73929_6895_1_1457 B K H a)) (ec73929_6895_1_49 (ec73929_6895_1_50 (ec73929_6895_1_1457 B K H a (ec73929_6895_1_63 B K H a)) (ec73929_6895_1_83 B)) (ec73929_6895_1_1367 B K H a p)) (Y i)), @Ne.{1} (ZMod p) (ec73929_6895_1_1623 B K H a p ec_h0 V) (ec73929_6895_1_1549 p ec_h0) → @Ne.{1} (ZMod p) (ec73929_6895_1_1645 B K H a p ec_h0 g x₀ ne I fin V M Y Z hM hY hZ y) (ec73929_6895_1_1549 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (x₀ : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) (hx : @Eq.{1} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.decode B K H a x₀) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.z₀ B K H a)) (ne : @Ne.{1} (ZMod p) (@Int.cast.{0} (ZMod p) (@AddGroupWithOne.toIntCast.{0} (ZMod p) (@Ring.toAddGroupWithOne.{0} (ZMod p) (@DivisionRing.toRing.{0} (ZMod p) (@Field.toDivisionRing.{0} (ZMod p) (@ZMod.instField p ec_h0))))) (x₀ (@Option.none.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))))) (@OfNat.ofNat.{0} (ZMod p) (nat_lit 0) (@Zero.toOfNat0.{0} (ZMod p) (@MulZeroClass.toZero.{0} (ZMod p) (@instMulZeroClassOfSemiring.{0} (ZMod p) (@CommSemiring.toSemiring.{0} (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0))))))))) (I : Type) (fin : Fintype.{0} I) (V : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0)) (M : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) (Y : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) (Z : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_733 B K H a) (ZMod p) (ec73929_6895_1_726 p ec_h0)) (hM : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1046 B K H a))) (ZMod p) (ec73929_6895_1_1036 p ec_h0) (@ec73929_6895_1_1047 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_1063 B K H a p)) (M i)) (hY : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1147 B K H a))) (ZMod p) (ec73929_6895_1_1142 p ec_h0) (@ec73929_6895_1_1151 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_1168 B K H a p)) (Y i)) (hZ : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1257 B K H a))) (ZMod p) (ec73929_6895_1_1239 p ec_h0) (@ec73929_6895_1_1254 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_1258 B K H a p)) (Z i)) (y : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1459 B K H a))) (ZMod p) (ec73929_6895_1_1441 p ec_h0) (@OAI.NumberTheory.ABC.Witt.scaledWt.{0} (ec73929_6895_1_1459 B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p (ec73929_6895_1_1457 B K H a)) (ec73929_6895_1_49 (ec73929_6895_1_50 (ec73929_6895_1_1457 B K H a (ec73929_6895_1_63 B K H a)) (ec73929_6895_1_83 B)) (ec73929_6895_1_1367 B K H a p)) (Y i)) ↦ @Eq.mpr.{0} (@Ne.{1} (ZMod p) (ec73929_6895_1_1645 B K H a p ec_h0 g x₀ ne I fin V M Y Z hM hY hZ y) (ec73929_6895_1_1549 p ec_h0)) (@Ne.{1} (ZMod p) (ec73929_6895_1_1623 B K H a p ec_h0 V) (ec73929_6895_1_1549 p ec_h0)) (ec73929_6895_1_1685 B K H a p ec_h0 g x₀ hx ne I fin V M Y Z hM hY hZ y)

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
theorem ec27162_8072_1_6172 :
    ∀ (H B K : Real) (θ : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 562949953421314000000003600) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ)) (ec27162_8072_1_3543 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_1228 (nat_lit 1)) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_5824 H B K θ

omit g in
theorem ec27162_8072_1_6346 :
    ∀ (H B K : Real) (θ : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 562949953421314000000003600) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ)) (ec27162_8072_1_3543 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_1228 (nat_lit 1)) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_6172 H B K θ

omit g in
theorem ec27162_8072_1_6557 :
    ∀ (H B K : Real) (θ : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 562949953421314000000003600) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ)) (ec27162_8072_1_3543 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_1228 (nat_lit 1)) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_6346 H B K θ

omit g in
theorem ec27162_8072_1_6754 :
    ∀ (H B K : Real) (θ : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 562949953421314000000003600) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ)) (ec27162_8072_1_3543 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_1228 (nat_lit 1)) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_6557 H B K θ

omit g in
theorem ec27162_8072_1_6929 :
    ∀ (H B K : Real) (θ : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 562949953421314000000003600) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ) ec27162_8072_1_519 (ec27162_8072_1_3685 H B θ) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_6740 H B K θ

omit g in
theorem ec27162_8072_1_6933 :
    ∀ (H B K : Real) (θ : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 562949953421314000000003600) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ)) (ec27162_8072_1_3543 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_1228 (nat_lit 1)) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_6754 H B K θ

omit g in
theorem ec27162_8072_1_6937 :
    ∀ (H B K : Real) (θ : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 562949953421314000000003600) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ) ec27162_8072_1_681 (ec27162_8072_1_3686 H B θ) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_6742 H B K θ

omit g in
theorem ec27162_8072_1_7116 :
    ∀ (H B K : Real) (θ : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 562949953421314000000003600) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ) ec27162_8072_1_817 (ec27162_8072_1_3687 H B θ) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_6931 H B K θ

omit g in
theorem ec27162_8072_1_7120 :
    ∀ (H B K : Real) (θ : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 562949953421314000000003600) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ) ec27162_8072_1_1127 (ec27162_8072_1_3690 H B K θ) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_6936 H B K θ

omit g in
theorem ec27162_8072_1_7132 :
    ∀ (H B K : Real) (θ : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 562949953421314000000003600) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ)) (ec27162_8072_1_3543 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_1228 (nat_lit 1)) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_6933 H B K θ

omit g in
theorem ec27162_8072_1_7134 :
    ∀ (H B K : Real) (θ : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 562949953421314000000003600) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ) ec27162_8072_1_681 (ec27162_8072_1_3686 H B θ) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_6937 H B K θ

omit g in
theorem ec27162_8072_1_7136 :
    ∀ (H B K : Real) (θ : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 562949953421314000000003600) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ) ec27162_8072_1_519 (ec27162_8072_1_3685 H B θ) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_6929 H B K θ

omit g in
theorem ec27162_8072_1_7139 :
    ∀ (H B K : Real) (θ : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 562949953421314000000003600) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ) ec27162_8072_1_1089 (ec27162_8072_1_3689 H B K θ) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_6947 H B K θ

omit g in
theorem ec27162_8072_1_7309 :
    ∀ (H B K : Real) (θ : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 562949953421314000000003600) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ) ec27162_8072_1_1089 (ec27162_8072_1_3689 H B K θ) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_7139 H B K θ

omit g in
theorem ec27162_8072_1_7314 :
    ∀ (H B K : Real) (θ : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 562949953421314000000003600) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ) ec27162_8072_1_681 (ec27162_8072_1_3686 H B θ) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_7134 H B K θ

omit g in
theorem ec27162_8072_1_7320 :
    ∀ (H B K : Real) (θ : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 562949953421314000000003600) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ) ec27162_8072_1_1127 (ec27162_8072_1_3690 H B K θ) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_7120 H B K θ

omit g in
theorem ec27162_8072_1_7323 :
    ∀ (H B K : Real) (θ : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 562949953421314000000003600) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ) ec27162_8072_1_519 (ec27162_8072_1_3685 H B θ) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_7136 H B K θ

omit g in
theorem ec27162_8072_1_7327 :
    ∀ (H B K : Real) (θ : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 562949953421314000000003600) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ) ec27162_8072_1_817 (ec27162_8072_1_3687 H B θ) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_7116 H B K θ

omit g in
theorem ec27162_8072_1_7328 :
    ∀ (H B K : Real) (θ : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 562949953421314000000003600) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ)) (ec27162_8072_1_3543 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_1228 (nat_lit 1)) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_7132 H B K θ

omit g in
theorem ec27162_8072_1_7495 :
    ∀ (H B K : Real) (θ : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 562949953421314000000003600) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ) ec27162_8072_1_519 (ec27162_8072_1_3685 H B θ) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_7323 H B K θ

omit g in
theorem ec27162_8072_1_7496 :
    ∀ (H B K : Real) (θ : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 562949953421314000000003600) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ)) (ec27162_8072_1_3543 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_1228 (nat_lit 1)) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_7328 H B K θ

omit g in
theorem ec27162_8072_1_7497 :
    ∀ (H B K : Real) (θ : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 562949953421314000000003600) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ) ec27162_8072_1_1089 (ec27162_8072_1_3689 H B K θ) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_7309 H B K θ

omit g in
theorem ec27162_8072_1_7499 :
    ∀ (H B K : Real) (θ : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 562949953421314000000003600) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ) ec27162_8072_1_681 (ec27162_8072_1_3686 H B θ) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_7314 H B K θ

omit g in
theorem ec27162_8072_1_7514 :
    ∀ (H B K : Real) (θ : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 562949953421314000000003600) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ) ec27162_8072_1_817 (ec27162_8072_1_3687 H B θ) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_7327 H B K θ

omit g in
theorem ec27162_8072_1_7519 :
    ∀ (H B K : Real) (θ : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 562949953421314000000003600) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ) ec27162_8072_1_1127 (ec27162_8072_1_3690 H B K θ) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_7320 H B K θ

omit g in
theorem ec27162_8072_1_7690 :
    ∀ (H B K : Real) (θ : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 562949953421314000000003600) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ)) (ec27162_8072_1_3543 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_1228 (nat_lit 1)) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_7496 H B K θ

omit g in
theorem ec27162_8072_1_7693 :
    ∀ (H B K : Real) (θ : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 562949953421314000000003600) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ) ec27162_8072_1_681 (ec27162_8072_1_3686 H B θ) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_7499 H B K θ

omit g in
theorem ec27162_8072_1_7697 :
    ∀ (H B K : Real) (θ : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 562949953421314000000003600) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ) ec27162_8072_1_519 (ec27162_8072_1_3685 H B θ) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_7495 H B K θ

omit g in
theorem ec27162_8072_1_7699 :
    ∀ (H B K : Real) (θ : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 562949953421314000000003600) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ) ec27162_8072_1_817 (ec27162_8072_1_3687 H B θ) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_7514 H B K θ

omit g in
theorem ec27162_8072_1_7702 :
    ∀ (H B K : Real) (θ : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 562949953421314000000003600) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ) ec27162_8072_1_1127 (ec27162_8072_1_3690 H B K θ) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_7519 H B K θ

omit g in
theorem ec27162_8072_1_7703 :
    ∀ (H B K : Real) (θ : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 562949953421314000000003600) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ) ec27162_8072_1_1089 (ec27162_8072_1_3689 H B K θ) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_7497 H B K θ

/-! ## Lift -/

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_HermiteCost
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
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
theorem ec85815_3236_1_570 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec85815_3236_1_57 (ec85815_3236_1_544 P C f) ec85815_3236_1_57 (ec85815_3236_1_544 P C f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_96 (ec85815_3236_1_544 P C f)

omit hf hc in
theorem ec85815_3236_1_579 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_3236_1_432 P f) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_3236_1_283 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_3236_1_432 P f) (ec85815_3236_1_283 P))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_3236_1_432 P f) → @LT.lt.{0} Real Real.instLT (ec85815_3236_1_283 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_3236_1_432 P f) (ec85815_3236_1_283 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec85815_3236_1_432 P f) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_3236_1_283 P) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_3236_1_432 P f) (ec85815_3236_1_283 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec85815_3236_1_432 P f) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (ec85815_3236_1_283 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_3236_1_432 P f) (ec85815_3236_1_283 P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_3236_1_432 P f) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_3236_1_283 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_3236_1_432 P f) (ec85815_3236_1_283 P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_3236_1_432 P f) → @LE.le.{0} Real Real.instLE (ec85815_3236_1_283 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_3236_1_432 P f) (ec85815_3236_1_283 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec85815_3236_1_432 P f) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_3236_1_283 P) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_3236_1_432 P f) (ec85815_3236_1_283 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec85815_3236_1_432 P f) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec85815_3236_1_283 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_3236_1_432 P f) (ec85815_3236_1_283 P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_3236_1_432 P f) → @LE.le.{0} Real Real.instLE (ec85815_3236_1_432 P f) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_3236_1_432 P f) (ec85815_3236_1_283 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_3236_1_283 P) → @LE.le.{0} Real Real.instLE (ec85815_3236_1_283 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_3236_1_432 P f) (ec85815_3236_1_283 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_3236_1_432 P f) (ec85815_3236_1_283 P)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_3236_1_432 P f) (ec85815_3236_1_283 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_3236_1_432 P f)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_3236_1_283 P)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_3236_1_432 P f) (ec85815_3236_1_283 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_3236_1_432 P f) (ec85815_3236_1_283 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_3236_1_432 P f)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_3236_1_283 P)))))))))))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec85815_3236_1_432 P f) (ec85815_3236_1_283 P)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_580 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec85815_3236_1_43 (ec85815_3236_1_558 P C)

omit hf hc in
theorem ec85815_3236_1_581 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec85815_3236_1_43 (ec85815_3236_1_558 P C) ec85815_3236_1_43 (ec85815_3236_1_558 P C) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 20) ec85815_3236_1_43 (ec85815_3236_1_558 P C)

omit hf hc in
theorem ec85815_3236_1_582 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec85815_3236_1_43 (ec85815_3236_1_558 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec85815_3236_1_43 (ec85815_3236_1_558 P C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_3236_1_43 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 20) ec85815_3236_1_43 (ec85815_3236_1_558 P C)

omit hf hc in
theorem ec85815_3236_1_583 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec85815_3236_1_43 (ec85815_3236_1_558 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec85815_3236_1_43 (ec85815_3236_1_558 P C)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_3236_1_43 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 20) ec85815_3236_1_43 (ec85815_3236_1_558 P C)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_587 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_473 P f (ec85815_3236_1_267 P)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_598 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_3236_1_79 (ec85815_3236_1_432 P f) (ec85815_3236_1_283 P))

omit hf hc in
theorem ec85815_3236_1_602 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (nat_lit 0) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec85815_3236_1_313 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 2) (ec85815_3236_1_211 P))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec85815_3236_1_313 P) (ec85815_3236_1_211 P) Bool.false (nat_lit 2) (nat_lit 0) (ec85815_3236_1_305 P)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_610 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1337128461708882217980) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1337128461708882217980) ec85815_3236_1_133) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1337128461708882217980) ec85815_3236_1_133 (ec85815_3236_1_42 P) (ec85815_3236_1_569 P)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_615 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48883067041668) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48883067041668) ec85815_3236_1_80) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48883067041668) ec85815_3236_1_80 ec85815_3236_1_199 (ec85815_3236_1_538 P)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_618 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22915844) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22915844) ec85815_3236_1_98) :=
  fun (f : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22915844) ec85815_3236_1_98 (ec85815_3236_1_321 f) ec85815_3236_1_419

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_619 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec85815_3236_1_16) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_61 (ec85815_3236_1_432 P f) (ec85815_3236_1_339 P f)

omit hf hc in
theorem ec85815_3236_1_637 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m ν : Nat), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_3236_1_587 P f) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_3236_1_155 m ν) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_3236_1_587 P f) (ec85815_3236_1_155 m ν))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_3236_1_587 P f) → @LT.lt.{0} Real Real.instLT (ec85815_3236_1_155 m ν) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_3236_1_587 P f) (ec85815_3236_1_155 m ν)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec85815_3236_1_587 P f) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_3236_1_155 m ν) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_3236_1_587 P f) (ec85815_3236_1_155 m ν)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec85815_3236_1_587 P f) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (ec85815_3236_1_155 m ν) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_3236_1_587 P f) (ec85815_3236_1_155 m ν))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_3236_1_587 P f) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_3236_1_155 m ν) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_3236_1_587 P f) (ec85815_3236_1_155 m ν))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_3236_1_587 P f) → @LE.le.{0} Real Real.instLE (ec85815_3236_1_155 m ν) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_3236_1_587 P f) (ec85815_3236_1_155 m ν)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec85815_3236_1_587 P f) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_3236_1_155 m ν) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_3236_1_587 P f) (ec85815_3236_1_155 m ν)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec85815_3236_1_587 P f) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec85815_3236_1_155 m ν) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_3236_1_587 P f) (ec85815_3236_1_155 m ν))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_3236_1_587 P f) → @LE.le.{0} Real Real.instLE (ec85815_3236_1_587 P f) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_3236_1_587 P f) (ec85815_3236_1_155 m ν)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_3236_1_155 m ν) → @LE.le.{0} Real Real.instLE (ec85815_3236_1_155 m ν) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_3236_1_587 P f) (ec85815_3236_1_155 m ν)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_3236_1_587 P f) (ec85815_3236_1_155 m ν)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_3236_1_587 P f) (ec85815_3236_1_155 m ν))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_3236_1_587 P f)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_3236_1_155 m ν)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_3236_1_587 P f) (ec85815_3236_1_155 m ν)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_3236_1_587 P f) (ec85815_3236_1_155 m ν))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_3236_1_587 P f)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_3236_1_155 m ν)))))))))))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m ν : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec85815_3236_1_587 P f) (ec85815_3236_1_155 m ν)

omit hf hc in
theorem ec85815_3236_1_647 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec85815_3236_1_57 (ec85815_3236_1_619 P f) ec85815_3236_1_57 (ec85815_3236_1_619 P f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_96 (ec85815_3236_1_619 P f)

omit hf hc in
theorem ec85815_3236_1_648 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec85815_3236_1_57 (ec85815_3236_1_619 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec85815_3236_1_57 (ec85815_3236_1_619 P f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_3236_1_57 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_87 (ec85815_3236_1_619 P f)

omit hf hc in
theorem ec85815_3236_1_649 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec85815_3236_1_57 (ec85815_3236_1_619 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec85815_3236_1_57 (ec85815_3236_1_619 P f)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_3236_1_57 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_84 (ec85815_3236_1_619 P f)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_657 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_85 (ec85815_3236_1_619 P f)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_660 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → Nat → Nat → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_79 (ec85815_3236_1_587 P f) (ec85815_3236_1_155 m ν)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_662 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → Nat → Nat → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m ν : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_3236_1_660 P f m ν)

omit hf hc in
theorem ec85815_3236_1_668 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → @LT.lt.{0} Real (@Preorder.toLT.{0} Real Real.instPreorder) ec85815_3236_1_76 f :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ @LT.lt.trans_le.{0} Real Real.instPreorder ec85815_3236_1_76 (ec85815_3236_1_263 P) f (Real.exp_pos (ec85815_3236_1_261 P)) (ec85815_3236_1_411 P f hf)

omit hf hc in
theorem ec85815_3236_1_683 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) f ec85815_3236_1_49) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ ec85815_3236_1_139 f (ec85815_3236_1_668 P f hf)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_689 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48883067041668) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48883067041668) ec85815_3236_1_111) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48883067041668) ec85815_3236_1_111 (ec85815_3236_1_203 P) (ec85815_3236_1_615 P)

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
theorem ec27420_2864_1_545 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec27420_2864_1_74 ec27420_2864_1_513 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec27420_2864_1_74 ec27420_2864_1_513 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1076) ec27420_2864_1_74 ec27420_2864_1_513

omit hy in
theorem ec27420_2864_1_546 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec27420_2864_1_82 ec27420_2864_1_512 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec27420_2864_1_82 ec27420_2864_1_512 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 503944) ec27420_2864_1_82 ec27420_2864_1_512

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Eff_External
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# External codes: coverage and elementary algorithms

This includes the basic algorithms not requiring real decision. E.g.,
decoding a polynomial needs semiring operations on its coefficient type;
encoding doesn't (sparse representation).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective

open Function

/-! ## Multivariate polynomials -/

open MvPolynomial

@[reducible] noncomputable def ec23517_9587_1_496 :
    (n : Nat) → Fin n → Nat :=
  fun (n : Nat) (i : Fin n) ↦ ec23517_9587_1_469 n i

@[reducible] noncomputable def ec23517_9587_1_497 :
    (α : Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → OAI.NumberTheory.Transcendence.Effective.PolyCode α → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) ↦ ec23517_9587_1_467 α h

@[reducible] noncomputable def ec23517_9587_1_498 :
    (n : Nat) → Fin n → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (n : Nat) (i : Fin n) ↦ ec23517_9587_1_464 n i

@[reducible] noncomputable def ec23517_9587_1_499 :
    (α : Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (Prod.{0, 0} (List.{0} Nat) α) :=
  fun (α : Type) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) ↦ ec23517_9587_1_465 α h

@[reducible] noncomputable def ec23517_9587_1_501 :
    (α : Type) → (n : Nat) → Fin n → ec23517_9587_1_9 α → Prod.{0, 0} (List.{0} Nat) α :=
  fun (α : Type) (n : Nat) (i : Fin n) ↦ ec23517_9587_1_474 α n i

@[reducible] noncomputable def ec23517_9587_1_502 :
    (α : Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → OAI.NumberTheory.Transcendence.Effective.PolyCode α → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) (l : OAI.NumberTheory.Transcendence.Effective.PolyCode α) ↦ ec23517_9587_1_497 α h l

@[reducible] noncomputable def ec23517_9587_1_503.{u_1} :
    (R : Type u_1) → (h : CommSemiring.{u_1} R) → (n : Nat) → @MvPolynomial.{0, u_1} (Fin n) R h → @MvPolynomial.{0, u_1} (Fin n) R h → @MvPolynomial.{0, u_1} (Fin n) R h :=
  fun (R : Type u_1) (h : CommSemiring.{u_1} R) (n : Nat) ↦ ec23517_9587_1_476.{u_1} R h n

@[reducible] noncomputable def ec23517_9587_1_504 :
    (α : Type) → (n : Nat) → Fin n → List.{0} (ec23517_9587_1_9 α) → List.{0} (ec23517_9587_1_9 α) :=
  fun (α : Type) (n : Nat) (i : Fin n) ↦ ec23517_9587_1_473 α n i

@[reducible] noncomputable def ec23517_9587_1_505.{u_1} :
    (R : Type u_1) → (h : CommSemiring.{u_1} R) → (n : Nat) → @MvPolynomial.{0, u_1} (Fin n) R h → @MvPolynomial.{0, u_1} (Fin n) R h → Prop :=
  fun (R : Type u_1) (h : CommSemiring.{u_1} R) (n : Nat) ↦ ec23517_9587_1_471.{u_1} R h n

@[reducible] noncomputable def ec23517_9587_1_506 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec23517_9587_1_472 token token_1 token_2

@[reducible] noncomputable def ec23517_9587_1_507 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EProg → OAI.NumberTheory.Transcendence.Effective.ETask → Prop :=
  fun (token token_1 token_2 token_3 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec23517_9587_1_481 token token_1 token_2 token_3

@[reducible] noncomputable def ec23517_9587_1_508 :
    (α : Type) → (n : Nat) → Fin n → OAI.NumberTheory.Transcendence.Effective.PolyCode α → List.{0} (ec23517_9587_1_9 α) :=
  fun (α : Type) (n : Nat) (i : Fin n) (l : OAI.NumberTheory.Transcendence.Effective.PolyCode α) ↦ ec23517_9587_1_504 α n i l

@[reducible] noncomputable def ec23517_9587_1_509 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec23517_9587_1_478 token token_1 token_2 token_3

@[reducible] noncomputable def ec23517_9587_1_510 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec23517_9587_1_480 token token_1 token_2 token_3

@[reducible] noncomputable def ec23517_9587_1_513.{u_1} :
    (R : Type u_1) → (h : CommSemiring.{u_1} R) → (n : Nat) → Fin n → @MvPolynomial.{0, u_1} (Fin n) R h :=
  fun (R : Type u_1) (h : CommSemiring.{u_1} R) (n : Nat) (i : Fin n) ↦ ec23517_9587_1_477.{u_1} R h n i

@[reducible] noncomputable def ec23517_9587_1_514.{u_1} :
    (α : Type) → (R : Type u_1) → (h : CommSemiring.{u_1} R) → (α → R) → (n : Nat) → OAI.NumberTheory.Transcendence.Effective.PolyCode α → @MvPolynomial.{0, u_1} (Fin n) R h :=
  fun (α : Type) (R : Type u_1) (h : CommSemiring.{u_1} R) (dec : α → R) (n : Nat) ↦ ec23517_9587_1_485.{u_1} α R h dec n

@[reducible] noncomputable def ec23517_9587_1_515.{u_1} :
    (R : Type u_1) → (h : CommSemiring.{u_1} R) → (n : Nat) → @MvPolynomial.{0, u_1} (Fin n) R h → Fin n → @MvPolynomial.{0, u_1} (Fin n) R h :=
  fun (R : Type u_1) (h : CommSemiring.{u_1} R) (n : Nat) (p : @MvPolynomial.{0, u_1} (Fin n) R h) (i : Fin n) ↦ ec23517_9587_1_483.{u_1} R h n p i

@[reducible] noncomputable def ec23517_9587_1_516.{u_1} :
    (α : Type) → (R : Type u_1) → (h : CommSemiring.{u_1} R) → (α → R) → (n : Nat) → OAI.NumberTheory.Transcendence.Effective.PolyCode α → @MvPolynomial.{0, u_1} (Fin n) R h :=
  fun (α : Type) (R : Type u_1) (h : CommSemiring.{u_1} R) (dec : α → R) (n : Nat) (l : OAI.NumberTheory.Transcendence.Effective.PolyCode α) ↦ ec23517_9587_1_514.{u_1} α R h dec n l

@[reducible] noncomputable def ec23517_9587_1_517 :
    (α : Type) → (n : Nat) → Fin n → OAI.NumberTheory.Transcendence.Effective.PolyCode α → ec23517_9587_1_9 α → Prop :=
  fun (α : Type) (n : Nat) (i : Fin n) (l : OAI.NumberTheory.Transcendence.Effective.PolyCode α) ↦ ec23517_9587_1_99 α (ec23517_9587_1_508 α n i l)

@[reducible] noncomputable def ec23517_9587_1_518 :
    (α : Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → (n : Nat) → Fin n → OAI.NumberTheory.Transcendence.Effective.PolyCode α → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) (n : Nat) (i : Fin n) (l : OAI.NumberTheory.Transcendence.Effective.PolyCode α) ↦ ec23517_9587_1_497 α h (ec23517_9587_1_508 α n i l)

@[reducible] noncomputable def ec23517_9587_1_519.{u_1} :
    (α : Type) → (R : Type u_1) → (h : CommSemiring.{u_1} R) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → (α → R) → (α → Prop) → (n : Nat) → @MvPolynomial.{0, u_1} (Fin n) R h → Fin n → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type) (R : Type u_1) (h : CommSemiring.{u_1} R) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) (dec : α → R) (good : α → Prop) (n : Nat) (p : @MvPolynomial.{0, u_1} (Fin n) R h) (i : Fin n) ↦ ec23517_9587_1_490.{u_1} α R h h_1 dec good n p i

@[reducible] noncomputable def ec23517_9587_1_520.{u_1} :
    (α : Type) → (R : Type u_1) → (h : CommSemiring.{u_1} R) → (α → R) → (n : Nat) → Fin n → OAI.NumberTheory.Transcendence.Effective.PolyCode α → @MvPolynomial.{0, u_1} (Fin n) R h :=
  fun (α : Type) (R : Type u_1) (h : CommSemiring.{u_1} R) (dec : α → R) (n : Nat) (i : Fin n) (l : OAI.NumberTheory.Transcendence.Effective.PolyCode α) ↦ ec23517_9587_1_514.{u_1} α R h dec n (ec23517_9587_1_508 α n i l)

@[reducible] noncomputable def ec23517_9587_1_521.{u_1} :
    (α : Type) → (R : Type u_1) → (h : CommSemiring.{u_1} R) → (α → R) → (n : Nat) → Fin n → OAI.NumberTheory.Transcendence.Effective.PolyCode α → @MvPolynomial.{0, u_1} (Fin n) R h :=
  fun (α : Type) (R : Type u_1) (h : CommSemiring.{u_1} R) (dec : α → R) (n : Nat) (i : Fin n) (l : OAI.NumberTheory.Transcendence.Effective.PolyCode α) ↦ ec23517_9587_1_503.{u_1} R h n (ec23517_9587_1_516.{u_1} α R h dec n l) (ec23517_9587_1_513.{u_1} R h n i)

@[reducible] noncomputable def ec23517_9587_1_523 :
    (α : Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (Prod.{0, 0} (List.{0} Nat) α) :=
  fun (α : Type) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) ↦ ec23517_9587_1_499 α h

@[reducible] noncomputable def ec23517_9587_1_524 :
    (n : Nat) → Fin n → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (n : Nat) (i : Fin n) ↦ ec23517_9587_1_491 n i

@[reducible] noncomputable def ec23517_9587_1_525 :
    (α : Type) → OAI.NumberTheory.Transcendence.Effective.PolyCode α → ec23517_9587_1_9 α → Prop :=
  fun (α : Type) (l : OAI.NumberTheory.Transcendence.Effective.PolyCode α) ↦ ec23517_9587_1_494 α l

@[reducible] noncomputable def ec23517_9587_1_526 :
    (n : Nat) → Fin n → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (n : Nat) (i : Fin n) ↦ ec23517_9587_1_498 n i

@[reducible] noncomputable def ec23517_9587_1_527 :
    (n : Nat) → Fin n → Nat :=
  fun (n : Nat) (i : Fin n) ↦ ec23517_9587_1_496 n i

@[reducible] noncomputable def ec23517_9587_1_528 :
    (α : Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → ec23517_9587_1_9 α → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) ↦ ec23517_9587_1_493 α h

@[reducible] noncomputable def ec23517_9587_1_529 :
    (n : Nat) → Fin n → List.{0} Nat → List.{0} Nat :=
  fun (n : Nat) (i : Fin n) ↦ ec23517_9587_1_492 n i

@[reducible] noncomputable def ec23517_9587_1_530 :
    (α : Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → List.{0} (ec23517_9587_1_9 α) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) ↦ ec23517_9587_1_495 α h

@[reducible] noncomputable def ec23517_9587_1_531 :
    (α : Type) → (n : Nat) → Fin n → ec23517_9587_1_9 α → Prod.{0, 0} (List.{0} Nat) α :=
  fun (α : Type) (n : Nat) (i : Fin n) ↦ ec23517_9587_1_501 α n i

@[reducible] noncomputable def ec23517_9587_1_533.{u_1} :
    (R : Type u_1) → (h : CommSemiring.{u_1} R) → (n : Nat) → @MvPolynomial.{0, u_1} (Fin n) R h → @MvPolynomial.{0, u_1} (Fin n) R h → Prop :=
  fun (R : Type u_1) (h : CommSemiring.{u_1} R) (n : Nat) ↦ ec23517_9587_1_505.{u_1} R h n

@[reducible] noncomputable def ec23517_9587_1_534 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec23517_9587_1_506 token token_1 token_2

@[reducible] noncomputable def ec23517_9587_1_535 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec23517_9587_1_509 token token_1 token_2 token_3

@[reducible] noncomputable def ec23517_9587_1_537 :
    (α : Type) → (n : Nat) → Fin n → OAI.NumberTheory.Transcendence.Effective.PolyCode α → List.{0} (ec23517_9587_1_9 α) :=
  fun (α : Type) (n : Nat) (i : Fin n) (l : OAI.NumberTheory.Transcendence.Effective.PolyCode α) ↦ ec23517_9587_1_508 α n i l

@[reducible] noncomputable def ec23517_9587_1_538 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec23517_9587_1_510 token token_1 token_2 token_3

@[reducible] noncomputable def ec23517_9587_1_540 :
    (α : Type) → (n : Nat) → Fin n → OAI.NumberTheory.Transcendence.Effective.PolyCode α → ec23517_9587_1_9 α → Prop :=
  fun (α : Type) (n : Nat) (i : Fin n) (l : OAI.NumberTheory.Transcendence.Effective.PolyCode α) ↦ ec23517_9587_1_517 α n i l

@[reducible] noncomputable def ec23517_9587_1_541 :
    (α : Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → (n : Nat) → Fin n → OAI.NumberTheory.Transcendence.Effective.PolyCode α → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) (n : Nat) (i : Fin n) (l : OAI.NumberTheory.Transcendence.Effective.PolyCode α) ↦ ec23517_9587_1_518 α h n i l

@[reducible] noncomputable def ec23517_9587_1_542.{u_1} :
    (R : Type u_1) → (h : CommSemiring.{u_1} R) → (n : Nat) → @MvPolynomial.{0, u_1} (Fin n) R h → Fin n → @MvPolynomial.{0, u_1} (Fin n) R h :=
  fun (R : Type u_1) (h : CommSemiring.{u_1} R) (n : Nat) (p : @MvPolynomial.{0, u_1} (Fin n) R h) (i : Fin n) ↦ ec23517_9587_1_515.{u_1} R h n p i

@[reducible] noncomputable def ec23517_9587_1_543.{u_1} :
    (α : Type) → (R : Type u_1) → (h : CommSemiring.{u_1} R) → (α → R) → (n : Nat) → OAI.NumberTheory.Transcendence.Effective.PolyCode α → @MvPolynomial.{0, u_1} (Fin n) R h :=
  fun (α : Type) (R : Type u_1) (h : CommSemiring.{u_1} R) (dec : α → R) (n : Nat) (l : OAI.NumberTheory.Transcendence.Effective.PolyCode α) ↦ ec23517_9587_1_516.{u_1} α R h dec n l

@[reducible] noncomputable def ec23517_9587_1_544.{u_1} :
    (α : Type) → (R : Type u_1) → (h : CommSemiring.{u_1} R) → (α → R) → (n : Nat) → Fin n → OAI.NumberTheory.Transcendence.Effective.PolyCode α → @MvPolynomial.{0, u_1} (Fin n) R h :=
  fun (α : Type) (R : Type u_1) (h : CommSemiring.{u_1} R) (dec : α → R) (n : Nat) (i : Fin n) (l : OAI.NumberTheory.Transcendence.Effective.PolyCode α) ↦ ec23517_9587_1_520.{u_1} α R h dec n i l

@[reducible] noncomputable def ec23517_9587_1_545.{u_1} :
    (α : Type) → (R : Type u_1) → (h : CommSemiring.{u_1} R) → (α → R) → (n : Nat) → Fin n → OAI.NumberTheory.Transcendence.Effective.PolyCode α → @MvPolynomial.{0, u_1} (Fin n) R h :=
  fun (α : Type) (R : Type u_1) (h : CommSemiring.{u_1} R) (dec : α → R) (n : Nat) (i : Fin n) (l : OAI.NumberTheory.Transcendence.Effective.PolyCode α) ↦ ec23517_9587_1_521.{u_1} α R h dec n i l

@[reducible] noncomputable def ec23517_9587_1_547 :
    (n : Nat) → Fin n → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (n : Nat) (i : Fin n) ↦ ec23517_9587_1_526 n i

@[reducible] noncomputable def ec23517_9587_1_548 :
    (α : Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → ec23517_9587_1_9 α → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) ↦ ec23517_9587_1_528 α h

@[reducible] noncomputable def ec23517_9587_1_549 :
    (α : Type) → ec23517_9587_1_9 α → List.{0} Nat :=
  fun (α : Type) (x : ec23517_9587_1_9 α) ↦ @ec23517_9587_1_1 α x

@[reducible] noncomputable def ec23517_9587_1_550 :
    (n : Nat) → Fin n → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (n : Nat) (i : Fin n) ↦ ec23517_9587_1_524 n i

@[reducible] noncomputable def ec23517_9587_1_551 :
    (n : Nat) → Fin n → List.{0} Nat → List.{0} Nat :=
  fun (n : Nat) (i : Fin n) ↦ ec23517_9587_1_529 n i

@[reducible] noncomputable def ec23517_9587_1_552 :
    (α : Type) → ec23517_9587_1_9 α → α :=
  fun (α : Type) (x : ec23517_9587_1_9 α) ↦ @ec23517_9587_1_4 α x

@[reducible] noncomputable def ec23517_9587_1_553 :
    (α : Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → ec23517_9587_1_9 α → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) (x : ec23517_9587_1_9 α) ↦ ec23517_9587_1_548 α h x

@[reducible] noncomputable def ec23517_9587_1_554 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec23517_9587_1_534 token token_1 token_2

@[reducible] noncomputable def ec23517_9587_1_555 :
    (α : Type) → ec23517_9587_1_9 α → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type) (x : ec23517_9587_1_9 α) ↦ ec23517_9587_1_12 (ec23517_9587_1_549 α x)

@[reducible] noncomputable def ec23517_9587_1_556 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec23517_9587_1_535 token token_1 token_2 token_3

@[reducible] noncomputable def ec23517_9587_1_557 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec23517_9587_1_538 token token_1 token_2 token_3

@[reducible] noncomputable def ec23517_9587_1_558 :
    (α : Type) → (n : Nat) → Fin n → ec23517_9587_1_9 α → List.{0} Nat :=
  fun (α : Type) (n : Nat) (i : Fin n) (x : ec23517_9587_1_9 α) ↦ ec23517_9587_1_551 n i (ec23517_9587_1_549 α x)

@[reducible] noncomputable def ec23517_9587_1_559 :
    (α : Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → ec23517_9587_1_9 α → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) (x : ec23517_9587_1_9 α) ↦ ec23517_9587_1_139 α h (ec23517_9587_1_552 α x)

@[reducible] noncomputable def ec23517_9587_1_560 :
    (α : Type) → (n : Nat) → Fin n → ec23517_9587_1_9 α → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type) (n : Nat) (i : Fin n) (x : ec23517_9587_1_9 α) ↦ ec23517_9587_1_12 (ec23517_9587_1_558 α n i x)

@[reducible] noncomputable def ec23517_9587_1_561 :
    (α : Type) → (n : Nat) → Fin n → ec23517_9587_1_9 α → α → Prod.{0, 0} (List.{0} Nat) α :=
  fun (α : Type) (n : Nat) (i : Fin n) (x : ec23517_9587_1_9 α) ↦ @ec23517_9587_1_2 α (ec23517_9587_1_558 α n i x)

@[reducible] noncomputable def ec23517_9587_1_562 :
    (α : Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → (n : Nat) → Fin n → ec23517_9587_1_9 α → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) (n : Nat) (i : Fin n) (x : ec23517_9587_1_9 α) ↦ ec23517_9587_1_548 α h (ec23517_9587_1_561 α n i x (ec23517_9587_1_552 α x))

@[reducible] noncomputable def ec23517_9587_1_563 :
    (α : Type) → ec23517_9587_1_9 α → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type) (x : ec23517_9587_1_9 α) ↦ ec23517_9587_1_555 α x

@[reducible] noncomputable def ec23517_9587_1_564 :
    (n : Nat) → Fin n → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (n : Nat) (i : Fin n) ↦ ec23517_9587_1_550 n i

@[reducible] noncomputable def ec23517_9587_1_565 :
    (n : Nat) → Fin n → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (n : Nat) (i : Fin n) ↦ ec23517_9587_1_547 n i

@[reducible] noncomputable def ec23517_9587_1_566 :
    (α : Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → ec23517_9587_1_9 α → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) (x : ec23517_9587_1_9 α) ↦ ec23517_9587_1_559 α h x

@[reducible] noncomputable def ec23517_9587_1_567 :
    (α : Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → ec23517_9587_1_9 α → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) (x : ec23517_9587_1_9 α) ↦ ec23517_9587_1_553 α h x

@[reducible] noncomputable def ec23517_9587_1_568 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec23517_9587_1_554 token token_1 token_2

@[reducible] noncomputable def ec23517_9587_1_569 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec23517_9587_1_556 token token_1 token_2 token_3

@[reducible] noncomputable def ec23517_9587_1_570 :
    (α : Type) → (n : Nat) → Fin n → ec23517_9587_1_9 α → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type) (n : Nat) (i : Fin n) (x : ec23517_9587_1_9 α) ↦ ec23517_9587_1_560 α n i x

@[reducible] noncomputable def ec23517_9587_1_571 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 token_4 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec23517_9587_1_557 token token_1 token_2 token_3 token_4

@[reducible] noncomputable def ec23517_9587_1_574 :
    (n : Nat) → Fin n → List.{0} Nat → List.{0} Nat :=
  fun (n : Nat) (i : Fin n) ↦ ec23517_9587_1_529 n i

@[reducible] noncomputable def ec23517_9587_1_575 :
    (α : Type) → OAI.NumberTheory.Transcendence.Effective.PolyCode α → ec23517_9587_1_9 α → Prop :=
  fun (α : Type) (l : OAI.NumberTheory.Transcendence.Effective.PolyCode α) ↦ ec23517_9587_1_525 α l

@[reducible] noncomputable def ec23517_9587_1_576 :
    (n : Nat) → Fin n → Nat :=
  fun (n : Nat) (i : Fin n) ↦ ec23517_9587_1_527 n i

@[reducible] noncomputable def ec23517_9587_1_577 :
    (α : Type) → (n : Nat) → Fin n → OAI.NumberTheory.Transcendence.Effective.PolyCode α → ec23517_9587_1_9 α → Prop :=
  fun (α : Type) (n : Nat) (i : Fin n) (l : OAI.NumberTheory.Transcendence.Effective.PolyCode α) ↦ ec23517_9587_1_540 α n i l

@[reducible] noncomputable def ec23517_9587_1_579 :
    (α : Type) → (n : Nat) → Fin n → OAI.NumberTheory.Transcendence.Effective.PolyCode α → ec23517_9587_1_9 α → ec23517_9587_1_9 α → Prop :=
  fun (α : Type) (n : Nat) (i : Fin n) (l : OAI.NumberTheory.Transcendence.Effective.PolyCode α) (t a : ec23517_9587_1_9 α) ↦ And (ec23517_9587_1_575 α l a) (ec23517_9587_1_74 α (@ec23517_9587_1_2 α (ec23517_9587_1_574 n i (@ec23517_9587_1_1 α a)) (@ec23517_9587_1_4 α a)) t)

@[reducible] noncomputable def ec23517_9587_1_580 :
    (α : Type) → ec23517_9587_1_9 α → List.{0} Nat :=
  fun (α : Type) (u : ec23517_9587_1_9 α) ↦ @ec23517_9587_1_1 α u

@[reducible] noncomputable def ec23517_9587_1_581 :
    (n : Nat) → Fin n → Nat :=
  fun (n : Nat) (i : Fin n) ↦ ec23517_9587_1_576 n i

@[reducible] noncomputable def ec23517_9587_1_582 :
    (α : Type) → ec23517_9587_1_9 α → α :=
  fun (α : Type) (u : ec23517_9587_1_9 α) ↦ @ec23517_9587_1_4 α u

@[reducible] noncomputable def ec23517_9587_1_583 :
    (α : Type) → ec23517_9587_1_9 α → Nat → Prop :=
  fun (α : Type) (u : ec23517_9587_1_9 α) ↦ ec23517_9587_1_13 (ec23517_9587_1_580 α u)

@[reducible] noncomputable def ec23517_9587_1_584 :
    (α : Type) → (n : Nat) → Fin n → OAI.NumberTheory.Transcendence.Effective.PolyCode α → ec23517_9587_1_9 α → Prop :=
  fun (α : Type) (n : Nat) (i : Fin n) (l : OAI.NumberTheory.Transcendence.Effective.PolyCode α) ↦ ec23517_9587_1_577 α n i l

@[reducible] noncomputable def ec23517_9587_1_585 :
    (α : Type) → (n : Nat) → Fin n → ec23517_9587_1_9 α → List.{0} Nat :=
  fun (α : Type) (n : Nat) (i : Fin n) (u : ec23517_9587_1_9 α) ↦ ec23517_9587_1_574 n i (ec23517_9587_1_580 α u)

@[reducible] noncomputable def ec23517_9587_1_586 :
    (α : Type) → (n : Nat) → Fin n → ec23517_9587_1_9 α → Prod.{0, 0} (List.{0} Nat) α :=
  fun (α : Type) (n : Nat) (i : Fin n) (u : ec23517_9587_1_9 α) ↦ @ec23517_9587_1_2 α (ec23517_9587_1_585 α n i u) (ec23517_9587_1_582 α u)

@[reducible] noncomputable def ec23517_9587_1_588 :
    (α : Type) → (n : Nat) → Fin n → ec23517_9587_1_9 α → Nat → Prop :=
  fun (α : Type) (n : Nat) (i : Fin n) (u : ec23517_9587_1_9 α) ↦ ec23517_9587_1_13 (@ec23517_9587_1_1 α (ec23517_9587_1_586 α n i u))

@[reducible] noncomputable def ec23517_9587_1_589 :
    (n : Nat) → Fin n → Nat :=
  fun (n : Nat) (i : Fin n) ↦ ec23517_9587_1_581 n i

@[reducible] noncomputable def ec23517_9587_1_590 :
    (α : Type) → ec23517_9587_1_9 α → Nat → Prop :=
  fun (α : Type) (u : ec23517_9587_1_9 α) ↦ ec23517_9587_1_583 α u

@[reducible] noncomputable def ec23517_9587_1_591 :
    (α : Type) → (n : Nat) → Fin n → OAI.NumberTheory.Transcendence.Effective.PolyCode α → ec23517_9587_1_9 α → Prop :=
  fun (α : Type) (n : Nat) (i : Fin n) (l : OAI.NumberTheory.Transcendence.Effective.PolyCode α) ↦ ec23517_9587_1_584 α n i l

@[reducible] noncomputable def ec23517_9587_1_592 :
    (α : Type) → (n : Nat) → Fin n → ec23517_9587_1_9 α → Prod.{0, 0} (List.{0} Nat) α :=
  fun (α : Type) (n : Nat) (i : Fin n) (u : ec23517_9587_1_9 α) ↦ ec23517_9587_1_586 α n i u

@[reducible] noncomputable def ec23517_9587_1_593 :
    (α : Type) → (n : Nat) → Fin n → ec23517_9587_1_9 α → Nat → Prop :=
  fun (α : Type) (n : Nat) (i : Fin n) (u : ec23517_9587_1_9 α) ↦ ec23517_9587_1_588 α n i u

@[reducible] noncomputable def ec23517_9587_1_595 :
    (n : Nat) → Fin n → Nat :=
  fun (n : Nat) (i : Fin n) ↦ ec23517_9587_1_589 n i

@[reducible] noncomputable def ec23517_9587_1_596 :
    (α : Type) → ec23517_9587_1_9 α → Nat → Prop :=
  fun (α : Type) (u : ec23517_9587_1_9 α) ↦ ec23517_9587_1_590 α u

@[reducible] noncomputable def ec23517_9587_1_597 :
    (α : Type) → (n : Nat) → Fin n → ec23517_9587_1_9 α → Nat → Prop :=
  fun (α : Type) (n : Nat) (i : Fin n) (u : ec23517_9587_1_9 α) ↦ ec23517_9587_1_593 α n i u

@[reducible] noncomputable def ec23517_9587_1_599 :
    (n : Nat) → Fin n → Nat :=
  fun (n : Nat) (i : Fin n) ↦ ec23517_9587_1_595 n i

@[reducible] noncomputable def ec23517_9587_1_600 :
    (α : Type) → ec23517_9587_1_9 α → Nat → Prop :=
  fun (α : Type) (u : ec23517_9587_1_9 α) ↦ ec23517_9587_1_596 α u

@[reducible] noncomputable def ec23517_9587_1_601 :
    (α : Type) → (n : Nat) → Fin n → ec23517_9587_1_9 α → Nat → Prop :=
  fun (α : Type) (n : Nat) (i : Fin n) (u : ec23517_9587_1_9 α) ↦ ec23517_9587_1_597 α n i u

@[reducible] noncomputable def ec23517_9587_1_602 :
    (n : Nat) → Fin n → Nat :=
  fun (n : Nat) (i : Fin n) ↦ ec23517_9587_1_599 n i

@[reducible] noncomputable def ec23517_9587_1_603 :
    (α : Type) → (n : Nat) → Fin n → ec23517_9587_1_9 α → Nat → Prop :=
  fun (α : Type) (n : Nat) (i : Fin n) (u : ec23517_9587_1_9 α) ↦ ec23517_9587_1_601 α n i u

end OAI.NumberTheory.Transcendence.Effective
end
end
end


