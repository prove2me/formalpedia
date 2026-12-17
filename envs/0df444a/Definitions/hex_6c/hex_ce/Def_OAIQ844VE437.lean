-- Prove2me | Definitions.hex_6c.hex_ce.Def_OAIQ844VE437
-- name    : OAIQ844VE437
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T23:34:26.488179+00:00
-- url     : https://prove2.me/theorems/6ccecca6-1915-500b-bb70-6cad57ebb34f
-- title:
--   Definitions bundle OAIQ844VE437 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 884 declarations of OpenAI's Lean: 833 definitions and 51 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_102`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_110`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_115`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_119`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_150`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_152`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_156`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_171`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_173`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_182`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_183`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_192`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_200`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_201`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_203`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_211`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_212`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_215`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_216`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_220`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_221`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_224`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_228`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_232`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_236`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_239`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_241`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_242`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_244`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_246`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_249`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_252`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_253`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_254`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_262`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_263`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_265`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_276`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_279`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_280` and 793 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_GluingCorrection`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/GluingCorrection.lean), [`EffectiveVojta_Obstruction_HermiteCost`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/HermiteCost.lean), [`EffectiveVojta_Obstruction_PaddedPath`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/PaddedPath.lean), [`Transcendence_Eff_External`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Eff/External.lean).
--
--   **Imports.** It imports the published bundle `Def_VojtaEffective`; the bundles `OAIQ844VE428`, `OAIQ844VE430`, `OAIQ844VE431` and `OAIQ844VE432` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE440` and `OAIQ844VE444`.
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
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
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
import Mathlib.Computability.PartrecCode
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finsupp.Option
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Permutation
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.Fold
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Real.Basic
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
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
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
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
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
import Definitions.hex_b8.hex_7a.Def_OAIQ844VE428
import Definitions.hex_42.hex_ec.Def_OAIQ844VE430
import Definitions.hex_54.hex_2a.Def_OAIQ844VE431
import Definitions.hex_55.hex_eb.Def_OAIQ844VE432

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
theorem ec73929_6895_1_1651 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (x₀ : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) (ne : @Ne.{1} (ZMod p) (@Int.cast.{0} (ZMod p) (@AddGroupWithOne.toIntCast.{0} (ZMod p) (@Ring.toAddGroupWithOne.{0} (ZMod p) (@DivisionRing.toRing.{0} (ZMod p) (@Field.toDivisionRing.{0} (ZMod p) (@ZMod.instField p ec_h0))))) (x₀ (@Option.none.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))))) (@OfNat.ofNat.{0} (ZMod p) (nat_lit 0) (@Zero.toOfNat0.{0} (ZMod p) (@MulZeroClass.toZero.{0} (ZMod p) (@instMulZeroClassOfSemiring.{0} (ZMod p) (@CommSemiring.toSemiring.{0} (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0))))))))) (I : Type) (M : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) (Y : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) (Z : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_733 B K H a) (ZMod p) (ec73929_6895_1_726 p ec_h0)) (hM : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1046 B K H a))) (ZMod p) (ec73929_6895_1_1036 p ec_h0) (@ec73929_6895_1_1047 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_1063 B K H a p)) (M i)) (hY : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1147 B K H a))) (ZMod p) (ec73929_6895_1_1142 p ec_h0) (@ec73929_6895_1_1151 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_1168 B K H a p)) (Y i)) (hZ : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1257 B K H a))) (ZMod p) (ec73929_6895_1_1239 p ec_h0) (@ec73929_6895_1_1254 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_1258 B K H a p)) (Z i)) (y : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1459 B K H a))) (ZMod p) (ec73929_6895_1_1441 p ec_h0) (@OAI.NumberTheory.ABC.Witt.scaledWt.{0} (ec73929_6895_1_1459 B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p (ec73929_6895_1_1457 B K H a)) (ec73929_6895_1_49 (ec73929_6895_1_50 (ec73929_6895_1_1457 B K H a (ec73929_6895_1_63 B K H a)) (ec73929_6895_1_83 B)) (ec73929_6895_1_1367 B K H a p)) (Y i)) (i : I), And (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_6895_1_1553 B K H a) p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_1555 B K H a) (ec73929_6895_1_86 B) (ec73929_6895_1_1636 B K H a p ec_h0 g x₀ ne I M Y Z hM hY hZ y i)) (And (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_6895_1_1553 B K H a) p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_1543 B K) (ec73929_6895_1_86 B) (@Classical.choose.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (fun (d : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_1553 B K H a) (ZMod p) (ec73929_6895_1_1544 p ec_h0)) ↦ And (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_6895_1_1553 B K H a) p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_1555 B K H a) (ec73929_6895_1_86 B) (ec73929_6895_1_1636 B K H a p ec_h0 g x₀ ne I M Y Z hM hY hZ y i)) (And (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_6895_1_1553 B K H a) p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_1543 B K) (ec73929_6895_1_86 B) d) (And (@Eq.{1} (ZMod p) (ec73929_6895_1_1614 B K H a p ec_h0 x₀ (ec73929_6895_1_1636 B K H a p ec_h0 g x₀ ne I M Y Z hM hY hZ y i)) (ec73929_6895_1_1549 p ec_h0)) (∀ (x : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int), @OAI.NumberTheory.ABC.Witt.Jet.{0, 0} p (ec73929_6895_1_1553 B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ZMod p) (ZMod.commRing p) ec_h0 (ec73929_6895_1_1579 B K H a p ec_h0 (ec73929_6895_1_1559 B K H a x)) (ec73929_6895_1_1574 B K H a p) (Y i) (ec73929_6895_1_1606 B K H a p ec_h0 (Z i)) → @OAI.NumberTheory.ABC.Witt.Jet.{0, 0} p (ec73929_6895_1_1553 B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ZMod p) (ZMod.commRing p) ec_h0 (ec73929_6895_1_1595 B K H a p ec_h0 x) (ec73929_6895_1_1574 B K H a p) (ec73929_6895_1_1582 B K H a p ec_h0 (ec73929_6895_1_1577 B K H a p ec_h0 (ec73929_6895_1_1602 B K H a p ec_h0 (M i) (Y i))) (ec73929_6895_1_1636 B K H a p ec_h0 g x₀ ne I M Y Z hM hY hZ y i)) (ec73929_6895_1_1607 B K H a p ec_h0 d))))) (@ec73929_6895_1_1597 B K H a p ec_h0 (fun (c : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_1553 B K H a) (ZMod p) (ec73929_6895_1_1544 p ec_h0)) ↦ @Exists.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_1553 B K H a) (ZMod p) (ec73929_6895_1_1544 p ec_h0)) fun (d : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_1553 B K H a) (ZMod p) (ec73929_6895_1_1544 p ec_h0)) ↦ And (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_6895_1_1553 B K H a) p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_1555 B K H a) (ec73929_6895_1_86 B) c) (And (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_6895_1_1553 B K H a) p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_1543 B K) (ec73929_6895_1_86 B) d) (And (@Eq.{1} (ZMod p) (ec73929_6895_1_1614 B K H a p ec_h0 x₀ c) (ec73929_6895_1_1549 p ec_h0)) (∀ (x : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int), @OAI.NumberTheory.ABC.Witt.Jet.{0, 0} p (ec73929_6895_1_1553 B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ZMod p) (ZMod.commRing p) ec_h0 (ec73929_6895_1_1579 B K H a p ec_h0 (ec73929_6895_1_1559 B K H a x)) (ec73929_6895_1_1574 B K H a p) (Y i) (ec73929_6895_1_1606 B K H a p ec_h0 (Z i)) → @OAI.NumberTheory.ABC.Witt.Jet.{0, 0} p (ec73929_6895_1_1553 B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ZMod p) (ZMod.commRing p) ec_h0 (ec73929_6895_1_1595 B K H a p ec_h0 x) (ec73929_6895_1_1574 B K H a p) (ec73929_6895_1_1582 B K H a p ec_h0 (ec73929_6895_1_1577 B K H a p ec_h0 (ec73929_6895_1_1602 B K H a p ec_h0 (M i) (Y i))) c) (ec73929_6895_1_1607 B K H a p ec_h0 d))))) (@ec73929_6895_1_611 B K H a p ec_h0 g x₀ ne (M i) (Y i) (Z i) (hM i) (hY i) (hZ i) (y i))))) (And (@Eq.{1} (ZMod p) (ec73929_6895_1_1614 B K H a p ec_h0 x₀ (ec73929_6895_1_1636 B K H a p ec_h0 g x₀ ne I M Y Z hM hY hZ y i)) (ec73929_6895_1_1549 p ec_h0)) (∀ (x : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int), @OAI.NumberTheory.ABC.Witt.Jet.{0, 0} p (ec73929_6895_1_1553 B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ZMod p) (ZMod.commRing p) ec_h0 (ec73929_6895_1_1579 B K H a p ec_h0 (ec73929_6895_1_1559 B K H a x)) (ec73929_6895_1_1574 B K H a p) (Y i) (ec73929_6895_1_1606 B K H a p ec_h0 (Z i)) → @OAI.NumberTheory.ABC.Witt.Jet.{0, 0} p (ec73929_6895_1_1553 B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ZMod p) (ZMod.commRing p) ec_h0 (ec73929_6895_1_1595 B K H a p ec_h0 x) (ec73929_6895_1_1574 B K H a p) (ec73929_6895_1_1582 B K H a p ec_h0 (ec73929_6895_1_1577 B K H a p ec_h0 (ec73929_6895_1_1602 B K H a p ec_h0 (M i) (Y i))) (ec73929_6895_1_1636 B K H a p ec_h0 g x₀ ne I M Y Z hM hY hZ y i)) (ec73929_6895_1_1607 B K H a p ec_h0 (@Classical.choose.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (fun (d : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_1553 B K H a) (ZMod p) (ec73929_6895_1_1544 p ec_h0)) ↦ And (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_6895_1_1553 B K H a) p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_1555 B K H a) (ec73929_6895_1_86 B) (ec73929_6895_1_1636 B K H a p ec_h0 g x₀ ne I M Y Z hM hY hZ y i)) (And (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_6895_1_1553 B K H a) p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_1543 B K) (ec73929_6895_1_86 B) d) (And (@Eq.{1} (ZMod p) (ec73929_6895_1_1614 B K H a p ec_h0 x₀ (ec73929_6895_1_1636 B K H a p ec_h0 g x₀ ne I M Y Z hM hY hZ y i)) (ec73929_6895_1_1549 p ec_h0)) (∀ (x : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int), @OAI.NumberTheory.ABC.Witt.Jet.{0, 0} p (ec73929_6895_1_1553 B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ZMod p) (ZMod.commRing p) ec_h0 (ec73929_6895_1_1579 B K H a p ec_h0 (ec73929_6895_1_1559 B K H a x)) (ec73929_6895_1_1574 B K H a p) (Y i) (ec73929_6895_1_1606 B K H a p ec_h0 (Z i)) → @OAI.NumberTheory.ABC.Witt.Jet.{0, 0} p (ec73929_6895_1_1553 B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ZMod p) (ZMod.commRing p) ec_h0 (ec73929_6895_1_1595 B K H a p ec_h0 x) (ec73929_6895_1_1574 B K H a p) (ec73929_6895_1_1582 B K H a p ec_h0 (ec73929_6895_1_1577 B K H a p ec_h0 (ec73929_6895_1_1602 B K H a p ec_h0 (M i) (Y i))) (ec73929_6895_1_1636 B K H a p ec_h0 g x₀ ne I M Y Z hM hY hZ y i)) (ec73929_6895_1_1607 B K H a p ec_h0 d))))) (@ec73929_6895_1_1597 B K H a p ec_h0 (fun (c : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_1553 B K H a) (ZMod p) (ec73929_6895_1_1544 p ec_h0)) ↦ @Exists.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_1553 B K H a) (ZMod p) (ec73929_6895_1_1544 p ec_h0)) fun (d : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_1553 B K H a) (ZMod p) (ec73929_6895_1_1544 p ec_h0)) ↦ And (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_6895_1_1553 B K H a) p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_1555 B K H a) (ec73929_6895_1_86 B) c) (And (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_6895_1_1553 B K H a) p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_1543 B K) (ec73929_6895_1_86 B) d) (And (@Eq.{1} (ZMod p) (ec73929_6895_1_1614 B K H a p ec_h0 x₀ c) (ec73929_6895_1_1549 p ec_h0)) (∀ (x : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int), @OAI.NumberTheory.ABC.Witt.Jet.{0, 0} p (ec73929_6895_1_1553 B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ZMod p) (ZMod.commRing p) ec_h0 (ec73929_6895_1_1579 B K H a p ec_h0 (ec73929_6895_1_1559 B K H a x)) (ec73929_6895_1_1574 B K H a p) (Y i) (ec73929_6895_1_1606 B K H a p ec_h0 (Z i)) → @OAI.NumberTheory.ABC.Witt.Jet.{0, 0} p (ec73929_6895_1_1553 B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ZMod p) (ZMod.commRing p) ec_h0 (ec73929_6895_1_1595 B K H a p ec_h0 x) (ec73929_6895_1_1574 B K H a p) (ec73929_6895_1_1582 B K H a p ec_h0 (ec73929_6895_1_1577 B K H a p ec_h0 (ec73929_6895_1_1602 B K H a p ec_h0 (M i) (Y i))) c) (ec73929_6895_1_1607 B K H a p ec_h0 d))))) (@ec73929_6895_1_611 B K H a p ec_h0 g x₀ ne (M i) (Y i) (Z i) (hM i) (hY i) (hZ i) (y i)))))))) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (x₀ : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) (ne : @Ne.{1} (ZMod p) (@Int.cast.{0} (ZMod p) (@AddGroupWithOne.toIntCast.{0} (ZMod p) (@Ring.toAddGroupWithOne.{0} (ZMod p) (@DivisionRing.toRing.{0} (ZMod p) (@Field.toDivisionRing.{0} (ZMod p) (@ZMod.instField p ec_h0))))) (x₀ (@Option.none.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))))) (@OfNat.ofNat.{0} (ZMod p) (nat_lit 0) (@Zero.toOfNat0.{0} (ZMod p) (@MulZeroClass.toZero.{0} (ZMod p) (@instMulZeroClassOfSemiring.{0} (ZMod p) (@CommSemiring.toSemiring.{0} (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0))))))))) (I : Type) (M : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) (Y : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) (Z : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_733 B K H a) (ZMod p) (ec73929_6895_1_726 p ec_h0)) (hM : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1046 B K H a))) (ZMod p) (ec73929_6895_1_1036 p ec_h0) (@ec73929_6895_1_1047 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_1063 B K H a p)) (M i)) (hY : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1147 B K H a))) (ZMod p) (ec73929_6895_1_1142 p ec_h0) (@ec73929_6895_1_1151 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_1168 B K H a p)) (Y i)) (hZ : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1257 B K H a))) (ZMod p) (ec73929_6895_1_1239 p ec_h0) (@ec73929_6895_1_1254 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_1258 B K H a p)) (Z i)) (y : ∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1459 B K H a))) (ZMod p) (ec73929_6895_1_1441 p ec_h0) (@OAI.NumberTheory.ABC.Witt.scaledWt.{0} (ec73929_6895_1_1459 B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p (ec73929_6895_1_1457 B K H a)) (ec73929_6895_1_49 (ec73929_6895_1_50 (ec73929_6895_1_1457 B K H a (ec73929_6895_1_63 B K H a)) (ec73929_6895_1_83 B)) (ec73929_6895_1_1367 B K H a p)) (Y i)) (i : I) ↦ @ec73929_6895_1_1597 B K H a p ec_h0 (fun (d : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_1553 B K H a) (ZMod p) (ec73929_6895_1_1544 p ec_h0)) ↦ And (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_6895_1_1553 B K H a) p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_1555 B K H a) (ec73929_6895_1_86 B) (ec73929_6895_1_1636 B K H a p ec_h0 g x₀ ne I M Y Z hM hY hZ y i)) (And (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_6895_1_1553 B K H a) p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_1543 B K) (ec73929_6895_1_86 B) d) (And (@Eq.{1} (ZMod p) (ec73929_6895_1_1614 B K H a p ec_h0 x₀ (ec73929_6895_1_1636 B K H a p ec_h0 g x₀ ne I M Y Z hM hY hZ y i)) (ec73929_6895_1_1549 p ec_h0)) (∀ (x : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int), @OAI.NumberTheory.ABC.Witt.Jet.{0, 0} p (ec73929_6895_1_1553 B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ZMod p) (ZMod.commRing p) ec_h0 (ec73929_6895_1_1579 B K H a p ec_h0 (ec73929_6895_1_1559 B K H a x)) (ec73929_6895_1_1574 B K H a p) (Y i) (ec73929_6895_1_1606 B K H a p ec_h0 (Z i)) → @OAI.NumberTheory.ABC.Witt.Jet.{0, 0} p (ec73929_6895_1_1553 B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ZMod p) (ZMod.commRing p) ec_h0 (ec73929_6895_1_1595 B K H a p ec_h0 x) (ec73929_6895_1_1574 B K H a p) (ec73929_6895_1_1582 B K H a p ec_h0 (ec73929_6895_1_1577 B K H a p ec_h0 (ec73929_6895_1_1602 B K H a p ec_h0 (M i) (Y i))) (ec73929_6895_1_1636 B K H a p ec_h0 g x₀ ne I M Y Z hM hY hZ y i)) (ec73929_6895_1_1607 B K H a p ec_h0 d))))) (@ec73929_6895_1_1597 B K H a p ec_h0 (fun (c : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_1553 B K H a) (ZMod p) (ec73929_6895_1_1544 p ec_h0)) ↦ @Exists.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_1553 B K H a) (ZMod p) (ec73929_6895_1_1544 p ec_h0)) fun (d : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_1553 B K H a) (ZMod p) (ec73929_6895_1_1544 p ec_h0)) ↦ And (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_6895_1_1553 B K H a) p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_1555 B K H a) (ec73929_6895_1_86 B) c) (And (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_6895_1_1553 B K H a) p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_1543 B K) (ec73929_6895_1_86 B) d) (And (@Eq.{1} (ZMod p) (ec73929_6895_1_1614 B K H a p ec_h0 x₀ c) (ec73929_6895_1_1549 p ec_h0)) (∀ (x : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int), @OAI.NumberTheory.ABC.Witt.Jet.{0, 0} p (ec73929_6895_1_1553 B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ZMod p) (ZMod.commRing p) ec_h0 (ec73929_6895_1_1579 B K H a p ec_h0 (ec73929_6895_1_1559 B K H a x)) (ec73929_6895_1_1574 B K H a p) (Y i) (ec73929_6895_1_1606 B K H a p ec_h0 (Z i)) → @OAI.NumberTheory.ABC.Witt.Jet.{0, 0} p (ec73929_6895_1_1553 B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ZMod p) (ZMod.commRing p) ec_h0 (ec73929_6895_1_1595 B K H a p ec_h0 x) (ec73929_6895_1_1574 B K H a p) (ec73929_6895_1_1582 B K H a p ec_h0 (ec73929_6895_1_1577 B K H a p ec_h0 (ec73929_6895_1_1602 B K H a p ec_h0 (M i) (Y i))) c) (ec73929_6895_1_1607 B K H a p ec_h0 d))))) (@ec73929_6895_1_611 B K H a p ec_h0 g x₀ ne (M i) (Y i) (Z i) (hM i) (hY i) (hZ i) (y i)))

end Augmented

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_HermiteCost
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0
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
theorem ec85815_3236_1_278 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv.{0} Real Real.instInv (ec85815_3236_1_267 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_3236_1_267 P)))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_3236_1_267 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Inv.inv.{0} Real Real.instInv (ec85815_3236_1_267 P))) (And (@LT.lt.{0} Real Real.instLT (ec85815_3236_1_267 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@Inv.inv.{0} Real Real.instInv (ec85815_3236_1_267 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_3236_1_267 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Inv.inv.{0} Real Real.instInv (ec85815_3236_1_267 P))) (@LE.le.{0} Real Real.instLE (ec85815_3236_1_267 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@Inv.inv.{0} Real Real.instInv (ec85815_3236_1_267 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.false (ec85815_3236_1_267 P)

omit hf hc in
theorem ec85815_3236_1_308 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) ec85815_3236_1_184 (ec85815_3236_1_208 P)) (ec85815_3236_1_208 P) Bool.false (nat_lit 4) (nat_lit 1) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec85815_3236_1_184 (ec85815_3236_1_208 P) Bool.false (nat_lit 4) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 4))

omit hf hc in
theorem ec85815_3236_1_322 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec85815_3236_1_313 P) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_3236_1_313 P) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec85815_3236_1_313 P)

omit hf hc in
theorem ec85815_3236_1_328 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec85815_3236_1_316 P) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_3236_1_316 P) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec85815_3236_1_316 P)

omit hf hc in
theorem ec85815_3236_1_386 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec85815_3236_1_73 P C) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec85815_3236_1_105 (ec85815_3236_1_73 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec85815_3236_1_105 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.zeroLinear ec85815_3236_1_105 ec85815_3236_1_62 Bool.false (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec85815_3236_1_52))) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLt ec85815_3236_1_52 (ec85815_3236_1_29 P C) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup.q_pos P C)).1

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_425 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_3236_1_422

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_426 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_3236_1_422

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_428 :
    Nat :=
  ec85815_3236_1_426 (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_429 :
    Nat :=
  ec85815_3236_1_425 (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_438 :
    Nat :=
  Nat.mul (nat_lit 69) ec85815_3236_1_429

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_440 :
    Nat :=
  ec85815_3236_1_425 ec85815_3236_1_26

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_441 :
    Nat :=
  ec85815_3236_1_426 ec85815_3236_1_26

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_442 :
    Nat :=
  Nat.add (nat_lit 0) ec85815_3236_1_428

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_450 :
    Nat :=
  ec85815_3236_1_426 ec85815_3236_1_45

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_451 :
    Nat :=
  Nat.mul (nat_lit 594) ec85815_3236_1_440

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_452 :
    Nat :=
  ec85815_3236_1_425 ec85815_3236_1_45

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_453 :
    Nat :=
  Nat.mul (nat_lit 100) ec85815_3236_1_441

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_456 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1419260)) ec85815_3236_1_442

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_460 :
    Nat :=
  ec85815_3236_1_425 ec85815_3236_1_98

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_461 :
    Nat :=
  ec85815_3236_1_426 ec85815_3236_1_98

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_466 :
    Nat :=
  ec85815_3236_1_426 ec85815_3236_1_115

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_470 :
    Nat :=
  ec85815_3236_1_425 ec85815_3236_1_115

omit hf hc in
theorem ec85815_3236_1_474 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_3236_1_253 P C f) ec85815_3236_1_204) (ec85815_3236_1_253 P C f) Bool.false (nat_lit 1) (nat_lit 2) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.right (ec85815_3236_1_253 P C f) ec85815_3236_1_204 Bool.false (nat_lit 1) (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.inv ec85815_3236_1_178 Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2)))

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_476 :
    Nat :=
  ec85815_3236_1_425 ec85815_3236_1_131

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_481 :
    Nat :=
  ec85815_3236_1_426 ec85815_3236_1_131

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_484 :
    Nat :=
  ec85815_3236_1_425 ec85815_3236_1_151

omit hf hc in
theorem ec85815_3236_1_485 :
    ∀ (f : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec85815_3236_1_41 (ec85815_3236_1_457 f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec85815_3236_1_41 (ec85815_3236_1_457 f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_3236_1_41 d) :=
  fun (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 44) ec85815_3236_1_41 (ec85815_3236_1_457 f)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_486 :
    Nat :=
  ec85815_3236_1_426 ec85815_3236_1_151

omit hf hc in
theorem ec85815_3236_1_489 :
    ∀ (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec85815_3236_1_41 (ec85815_3236_1_457 f) ec85815_3236_1_41 (ec85815_3236_1_457 f) :=
  fun (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 44) ec85815_3236_1_41 (ec85815_3236_1_457 f)

omit hf hc in
theorem ec85815_3236_1_490 :
    ∀ (f : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec85815_3236_1_41 (ec85815_3236_1_457 f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec85815_3236_1_41 (ec85815_3236_1_457 f)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_3236_1_41 d) :=
  fun (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 44) ec85815_3236_1_41 (ec85815_3236_1_457 f)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_495 :
    Nat :=
  ec85815_3236_1_425 ec85815_3236_1_157

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_499 :
    Nat :=
  ec85815_3236_1_426 ec85815_3236_1_157

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_504 :
    Nat :=
  ec85815_3236_1_426 ec85815_3236_1_167

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_507 :
    Nat :=
  ec85815_3236_1_425 ec85815_3236_1_167

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_511 :
    Nat :=
  ec85815_3236_1_426 ec85815_3236_1_181

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_512 :
    Nat :=
  Nat.mul (nat_lit 7) ec85815_3236_1_507

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_513 :
    Nat :=
  ec85815_3236_1_425 ec85815_3236_1_181

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_521 :
    Nat :=
  ec85815_3236_1_426 ec85815_3236_1_197

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_524 :
    Nat :=
  ec85815_3236_1_425 ec85815_3236_1_197

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_525 :
    Nat :=
  ec85815_3236_1_426 ec85815_3236_1_222

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_526 :
    Nat :=
  ec85815_3236_1_425 ec85815_3236_1_222

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_527 :
    Nat :=
  Nat.mul (nat_lit 6) ec85815_3236_1_524

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_528 :
    Nat :=
  Nat.mul (nat_lit 256) ec85815_3236_1_521

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_535 :
    Nat :=
  ec85815_3236_1_425 ec85815_3236_1_229

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_536 :
    Nat :=
  ec85815_3236_1_426 ec85815_3236_1_229

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_541 :
    Nat :=
  ec85815_3236_1_425 ec85815_3236_1_241

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_542 :
    Nat :=
  ec85815_3236_1_426 ec85815_3236_1_241

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_543 :
    Nat :=
  ec85815_3236_1_425 ec85815_3236_1_248

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_545 :
    Nat :=
  ec85815_3236_1_426 ec85815_3236_1_248

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_548 :
    Nat :=
  ec85815_3236_1_426 ec85815_3236_1_256

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_550 :
    Nat :=
  ec85815_3236_1_425 ec85815_3236_1_256

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_554 :
    Nat :=
  ec85815_3236_1_425 ec85815_3236_1_259

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_555 :
    Nat :=
  ec85815_3236_1_426 ec85815_3236_1_259

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_561 :
    Nat :=
  ec85815_3236_1_425 ec85815_3236_1_271

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_562 :
    Nat :=
  ec85815_3236_1_426 ec85815_3236_1_271

omit hf hc in
theorem ec85815_3236_1_565 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec85815_3236_1_57 (ec85815_3236_1_544 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec85815_3236_1_57 (ec85815_3236_1_544 P C f)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_3236_1_57 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_84 (ec85815_3236_1_544 P C f)

omit hf hc in
theorem ec85815_3236_1_567 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec85815_3236_1_57 (ec85815_3236_1_544 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec85815_3236_1_57 (ec85815_3236_1_544 P C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_3236_1_57 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_87 (ec85815_3236_1_544 P C f)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_571 :
    Nat :=
  ec85815_3236_1_426 ec85815_3236_1_279

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_572 :
    Nat :=
  ec85815_3236_1_425 ec85815_3236_1_279

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_574 :
    Nat :=
  ec85815_3236_1_426 ec85815_3236_1_287

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_575 :
    Nat :=
  ec85815_3236_1_425 ec85815_3236_1_287

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_576 :
    Nat :=
  ec85815_3236_1_426 ec85815_3236_1_293

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_577 :
    Nat :=
  ec85815_3236_1_425 ec85815_3236_1_293

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_584 :
    Nat :=
  ec85815_3236_1_426 ec85815_3236_1_294

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_585 :
    Nat :=
  ec85815_3236_1_425 ec85815_3236_1_294

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_590 :
    Nat :=
  ec85815_3236_1_426 ec85815_3236_1_299

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_591 :
    Nat :=
  Nat.mul (nat_lit 5) ec85815_3236_1_585

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_593 :
    Nat :=
  Nat.mul (nat_lit 10) ec85815_3236_1_584

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_594 :
    Nat :=
  ec85815_3236_1_425 ec85815_3236_1_299

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_595 :
    Nat :=
  ec85815_3236_1_425 ec85815_3236_1_309

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_596 :
    Nat :=
  ec85815_3236_1_426 ec85815_3236_1_309

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_600 :
    Nat :=
  ec85815_3236_1_425 ec85815_3236_1_323

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_601 :
    Nat :=
  ec85815_3236_1_426 ec85815_3236_1_323

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_604 :
    Nat :=
  ec85815_3236_1_426 ec85815_3236_1_333

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_605 :
    Nat :=
  ec85815_3236_1_425 ec85815_3236_1_333

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_608 :
    Nat :=
  ec85815_3236_1_426 ec85815_3236_1_342

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_609 :
    Nat :=
  ec85815_3236_1_425 ec85815_3236_1_342

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_612 :
    Nat :=
  ec85815_3236_1_425 ec85815_3236_1_350

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_614 :
    Nat :=
  ec85815_3236_1_426 ec85815_3236_1_350

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_616 :
    Nat :=
  ec85815_3236_1_426 ec85815_3236_1_362

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_617 :
    Nat :=
  ec85815_3236_1_425 ec85815_3236_1_362

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_623 :
    Nat :=
  ec85815_3236_1_425 ec85815_3236_1_374

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_627 :
    Nat :=
  ec85815_3236_1_426 ec85815_3236_1_374

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_630 :
    Nat :=
  ec85815_3236_1_426 ec85815_3236_1_381

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_633 :
    Nat :=
  ec85815_3236_1_425 ec85815_3236_1_381

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_640 :
    Nat :=
  ec85815_3236_1_426 ec85815_3236_1_392

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_641 :
    Nat :=
  Nat.mul (nat_lit 3) ec85815_3236_1_633

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_642 :
    Nat :=
  ec85815_3236_1_425 ec85815_3236_1_392

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_643 :
    Nat :=
  Nat.mul (nat_lit 2) ec85815_3236_1_630

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_650 :
    Nat :=
  Nat.mul (nat_lit 2) ec85815_3236_1_640

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_652 :
    Nat :=
  ec85815_3236_1_426 ec85815_3236_1_402

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_653 :
    Nat :=
  Nat.mul (nat_lit 6) ec85815_3236_1_642

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_654 :
    Nat :=
  ec85815_3236_1_425 ec85815_3236_1_402

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_656 :
    Nat :=
  Nat.mul (nat_lit 1) ec85815_3236_1_642

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_658 :
    Nat :=
  ec85815_3236_1_426 ec85815_3236_1_408

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_659 :
    Nat :=
  ec85815_3236_1_425 ec85815_3236_1_408

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_663 :
    Nat :=
  ec85815_3236_1_426 ec85815_3236_1_415

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_664 :
    Nat :=
  ec85815_3236_1_425 ec85815_3236_1_415

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_675 :
    Nat :=
  Nat.add ec85815_3236_1_438 ec85815_3236_1_453

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_679 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 20568)) ec85815_3236_1_675

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_690 :
    Nat :=
  Nat.add ec85815_3236_1_476 ec85815_3236_1_450

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_695 :
    Nat :=
  ec85815_3236_1_15 ec85815_3236_1_690

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_711 :
    Nat :=
  Nat.add ec85815_3236_1_451 ec85815_3236_1_528

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_715 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2449)) ec85815_3236_1_711

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_723 :
    Nat :=
  Nat.add ec85815_3236_1_526 ec85815_3236_1_495

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_728 :
    Nat :=
  Nat.add ec85815_3236_1_527 ec85815_3236_1_511

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_730 :
    Nat :=
  ec85815_3236_1_15 ec85815_3236_1_728

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_732 :
    Nat :=
  Nat.add ec85815_3236_1_535 ec85815_3236_1_541

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_733 :
    Nat :=
  Nat.add ec85815_3236_1_575 ec85815_3236_1_484

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_739 :
    Nat :=
  Nat.add ec85815_3236_1_460 ec85815_3236_1_601

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_741 :
    Nat :=
  ec85815_3236_1_10 ec85815_3236_1_739

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_743 :
    Nat :=
  Nat.add ec85815_3236_1_470 ec85815_3236_1_604

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_745 :
    Nat :=
  ec85815_3236_1_10 ec85815_3236_1_743

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_746 :
    Nat :=
  Nat.add ec85815_3236_1_543 ec85815_3236_1_562

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_747 :
    Nat :=
  Nat.add ec85815_3236_1_571 ec85815_3236_1_542

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_748 :
    Nat :=
  Nat.add ec85815_3236_1_550 ec85815_3236_1_554

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_749 :
    Nat :=
  Nat.add ec85815_3236_1_452 ec85815_3236_1_630

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_750 :
    Nat :=
  Nat.add ec85815_3236_1_440 ec85815_3236_1_640

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_752 :
    Nat :=
  ec85815_3236_1_10 ec85815_3236_1_746

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_753 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 601599)) ec85815_3236_1_750

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_755 :
    Nat :=
  ec85815_3236_1_15 ec85815_3236_1_749

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_756 :
    Nat :=
  Nat.add ec85815_3236_1_591 ec85815_3236_1_536

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_759 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 25599)) ec85815_3236_1_756

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_762 :
    Nat :=
  Nat.add ec85815_3236_1_640 ec85815_3236_1_499

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_763 :
    Nat :=
  Nat.add ec85815_3236_1_633 ec85815_3236_1_504

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_765 :
    Nat :=
  Nat.add ec85815_3236_1_576 ec85815_3236_1_574

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_766 :
    Nat :=
  ec85815_3236_1_10 ec85815_3236_1_762

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_767 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 89599)) ec85815_3236_1_763

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_769 :
    Nat :=
  Nat.add ec85815_3236_1_617 ec85815_3236_1_535

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_770 :
    Nat :=
  ec85815_3236_1_10 ec85815_3236_1_765

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_772 :
    Nat :=
  Nat.add ec85815_3236_1_653 ec85815_3236_1_513

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_774 :
    Nat :=
  Nat.add ec85815_3236_1_656 ec85815_3236_1_524

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_775 :
    Nat :=
  Nat.add ec85815_3236_1_577 ec85815_3236_1_593

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_777 :
    Nat :=
  Nat.add ec85815_3236_1_512 ec85815_3236_1_663

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_778 :
    Nat :=
  ec85815_3236_1_10 ec85815_3236_1_775

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_779 :
    Nat :=
  ec85815_3236_1_10 ec85815_3236_1_777

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_780 :
    Nat :=
  Nat.add ec85815_3236_1_594 ec85815_3236_1_595

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_784 :
    Nat :=
  Nat.add ec85815_3236_1_600 ec85815_3236_1_605

omit hf hc in
theorem ec85815_3236_1_785 :
    ∀ (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec85815_3236_1_41 (ec85815_3236_1_457 f) ec85815_3236_1_22 (ec85815_3236_1_235 f) :=
  fun (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 44) ec85815_3236_1_41 (ec85815_3236_1_457 f) ec85815_3236_1_22 (ec85815_3236_1_311 f) (ec85815_3236_1_235 f) (ec85815_3236_1_489 f)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_788 :
    Nat :=
  Nat.add ec85815_3236_1_627 ec85815_3236_1_596

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_790 :
    Nat :=
  Nat.add ec85815_3236_1_608 ec85815_3236_1_614

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_791 :
    Nat :=
  ec85815_3236_1_10 ec85815_3236_1_788

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_795 :
    Nat :=
  Nat.add ec85815_3236_1_609 ec85815_3236_1_643

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_796 :
    Nat :=
  ec85815_3236_1_10 ec85815_3236_1_795

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_797 :
    Nat :=
  Nat.add ec85815_3236_1_612 ec85815_3236_1_650

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_798 :
    Nat :=
  Nat.add ec85815_3236_1_723 ec85815_3236_1_466

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_799 :
    Nat :=
  ec85815_3236_1_10 ec85815_3236_1_798

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_800 :
    Nat :=
  ec85815_3236_1_10 ec85815_3236_1_797

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_801 :
    Nat :=
  Nat.add ec85815_3236_1_623 ec85815_3236_1_658

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_802 :
    Nat :=
  Nat.add ec85815_3236_1_641 ec85815_3236_1_652

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_803 :
    Nat :=
  Nat.add ec85815_3236_1_654 ec85815_3236_1_642

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_804 :
    Nat :=
  ec85815_3236_1_10 ec85815_3236_1_801

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_806 :
    Nat :=
  ec85815_3236_1_10 ec85815_3236_1_802

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_807 :
    Nat :=
  Nat.add ec85815_3236_1_733 ec85815_3236_1_461

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_808 :
    Nat :=
  ec85815_3236_1_10 ec85815_3236_1_807

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_809 :
    Nat :=
  Nat.add ec85815_3236_1_659 ec85815_3236_1_664

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_812 :
    Nat :=
  ec85815_3236_1_10 ec85815_3236_1_809

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_813 :
    Nat :=
  Nat.add ec85815_3236_1_745 ec85815_3236_1_456

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_815 :
    Nat :=
  Nat.add ec85815_3236_1_732 ec85815_3236_1_525

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_816 :
    Nat :=
  ec85815_3236_1_10 ec85815_3236_1_815

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_822 :
    Nat :=
  Nat.add ec85815_3236_1_748 ec85815_3236_1_545

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_823 :
    Nat :=
  Nat.add ec85815_3236_1_772 ec85815_3236_1_481

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_824 :
    Nat :=
  ec85815_3236_1_10 ec85815_3236_1_822

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_826 :
    Nat :=
  ec85815_3236_1_15 ec85815_3236_1_823

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_827 :
    Nat :=
  Nat.add ec85815_3236_1_774 ec85815_3236_1_486

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_828 :
    Nat :=
  Nat.add ec85815_3236_1_561 ec85815_3236_1_747

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_829 :
    Nat :=
  ec85815_3236_1_10 ec85815_3236_1_828

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_830 :
    Nat :=
  ec85815_3236_1_10 ec85815_3236_1_827

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_836 :
    Nat :=
  Nat.add ec85815_3236_1_780 ec85815_3236_1_548

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_838 :
    Nat :=
  ec85815_3236_1_10 ec85815_3236_1_836

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_839 :
    Nat :=
  Nat.add ec85815_3236_1_769 ec85815_3236_1_590

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_841 :
    Nat :=
  ec85815_3236_1_10 ec85815_3236_1_839

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_842 :
    Nat :=
  Nat.add ec85815_3236_1_784 ec85815_3236_1_555

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_843 :
    Nat :=
  ec85815_3236_1_10 ec85815_3236_1_842

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_848 :
    Nat :=
  Nat.add ec85815_3236_1_572 ec85815_3236_1_790

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_850 :
    Nat :=
  ec85815_3236_1_10 ec85815_3236_1_848

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_854 :
    Nat :=
  Nat.add ec85815_3236_1_679 ec85815_3236_1_770

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_855 :
    Nat :=
  Nat.add ec85815_3236_1_715 ec85815_3236_1_755

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_862 :
    Nat :=
  Nat.add ec85815_3236_1_803 ec85815_3236_1_616

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_863 :
    Nat :=
  ec85815_3236_1_10 ec85815_3236_1_862

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_866 :
    Nat :=
  Nat.add ec85815_3236_1_766 ec85815_3236_1_730

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_871 :
    Nat :=
  Nat.add ec85815_3236_1_759 ec85815_3236_1_778

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_877 :
    Nat :=
  Nat.add ec85815_3236_1_753 ec85815_3236_1_806

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_882 :
    Nat :=
  Nat.add ec85815_3236_1_791 ec85815_3236_1_796

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_883 :
    Nat :=
  Nat.add ec85815_3236_1_812 ec85815_3236_1_779

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_884 :
    Nat :=
  Nat.add ec85815_3236_1_767 ec85815_3236_1_816

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_885 :
    Nat :=
  Nat.add ec85815_3236_1_741 ec85815_3236_1_829

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_888 :
    Nat :=
  Nat.add ec85815_3236_1_752 ec85815_3236_1_824

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_890 :
    Nat :=
  Nat.add ec85815_3236_1_800 ec85815_3236_1_804

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_891 :
    Nat :=
  Nat.add ec85815_3236_1_808 ec85815_3236_1_799

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_896 :
    Nat :=
  Nat.add ec85815_3236_1_826 ec85815_3236_1_830

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_901 :
    Nat :=
  Nat.add ec85815_3236_1_813 ec85815_3236_1_854

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_903 :
    Nat :=
  Nat.add ec85815_3236_1_841 ec85815_3236_1_843

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_909 :
    Nat :=
  Nat.add ec85815_3236_1_850 ec85815_3236_1_863

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_912 :
    Nat :=
  Nat.add ec85815_3236_1_695 ec85815_3236_1_896

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_913 :
    Nat :=
  Nat.add ec85815_3236_1_866 ec85815_3236_1_855

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_919 :
    Nat :=
  Nat.add ec85815_3236_1_838 ec85815_3236_1_888

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_925 :
    Nat :=
  Nat.add ec85815_3236_1_871 ec85815_3236_1_882

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_930 :
    Nat :=
  Nat.add ec85815_3236_1_890 ec85815_3236_1_877

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_932 :
    Nat :=
  Nat.add ec85815_3236_1_884 ec85815_3236_1_891

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_970 :
    Nat :=
  Nat.add ec85815_3236_1_909 ec85815_3236_1_885

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_973 :
    Nat :=
  Nat.add ec85815_3236_1_883 ec85815_3236_1_912

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_984 :
    Nat :=
  Nat.add ec85815_3236_1_898 ec85815_3236_1_915

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_987 :
    Nat :=
  Nat.add ec85815_3236_1_903 ec85815_3236_1_919

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_990 :
    Nat :=
  Nat.add ec85815_3236_1_901 ec85815_3236_1_925

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_993 :
    Nat :=
  Nat.add ec85815_3236_1_913 ec85815_3236_1_932

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_996 :
    Nat :=
  Nat.add ec85815_3236_1_920 ec85815_3236_1_929

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_1002 :
    Nat :=
  Nat.add ec85815_3236_1_930 ec85815_3236_1_973

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_1022 :
    Nat :=
  Nat.add ec85815_3236_1_970 ec85815_3236_1_987

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_1027 :
    Nat :=
  Nat.add ec85815_3236_1_990 ec85815_3236_1_1002

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_1028 :
    Nat :=
  Nat.add ec85815_3236_1_993 ec85815_3236_1_1022

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_PaddedPath
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatMstar _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN_1 _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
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
@[reducible] noncomputable def ec27420_2864_1_102 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27420_2864_1_82

omit hy in
@[reducible] noncomputable def ec27420_2864_1_110 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27420_2864_1_82

omit hy in
@[reducible] noncomputable def ec27420_2864_1_115 :
    Nat :=
  ec27420_2864_1_110 (nat_lit 1)

omit hy in
@[reducible] noncomputable def ec27420_2864_1_119 :
    Nat :=
  ec27420_2864_1_102 (nat_lit 1)

omit hy in
theorem ec27420_2864_1_134 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec27420_2864_1_76) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec27420_2864_1_76 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec27420_2864_1_76 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27420_2864_1_76 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 16124) ec27420_2864_1_76

omit hy in
@[reducible] noncomputable def ec27420_2864_1_150 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27420_2864_1_122

omit hy in
@[reducible] noncomputable def ec27420_2864_1_152 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27420_2864_1_122

omit hy in
@[reducible] noncomputable def ec27420_2864_1_156 :
    Nat :=
  ec27420_2864_1_152 (nat_lit 1)

omit hy in
@[reducible] noncomputable def ec27420_2864_1_171 :
    Nat :=
  ec27420_2864_1_110 ec27420_2864_1_18

omit hy in
@[reducible] noncomputable def ec27420_2864_1_173 :
    Nat :=
  ec27420_2864_1_150 (nat_lit 1)

omit hy in
@[reducible] noncomputable def ec27420_2864_1_182 :
    Nat :=
  ec27420_2864_1_102 ec27420_2864_1_18

omit hy in
@[reducible] noncomputable def ec27420_2864_1_183 :
    Nat :=
  Nat.mul (nat_lit 69) ec27420_2864_1_115

omit hy in
@[reducible] noncomputable def ec27420_2864_1_192 :
    Nat :=
  ec27420_2864_1_102 ec27420_2864_1_47

omit hy in
@[reducible] noncomputable def ec27420_2864_1_200 :
    Nat :=
  Nat.add (nat_lit 0) ec27420_2864_1_173

omit hy in
@[reducible] noncomputable def ec27420_2864_1_201 :
    Nat :=
  ec27420_2864_1_152 ec27420_2864_1_7

omit hy in
@[reducible] noncomputable def ec27420_2864_1_203 :
    Nat :=
  Nat.mul (nat_lit 7) ec27420_2864_1_173

omit hy in
@[reducible] noncomputable def ec27420_2864_1_211 :
    Nat :=
  Nat.mul (nat_lit 256) ec27420_2864_1_182

omit hy in
@[reducible] noncomputable def ec27420_2864_1_212 :
    Nat :=
  ec27420_2864_1_150 ec27420_2864_1_7

omit hy in
@[reducible] noncomputable def ec27420_2864_1_215 :
    Nat :=
  ec27420_2864_1_110 ec27420_2864_1_47

omit hy in
@[reducible] noncomputable def ec27420_2864_1_216 :
    Nat :=
  Nat.mul (nat_lit 263925) ec27420_2864_1_156

omit hy in
theorem ec27420_2864_1_218 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec27420_2864_1_4 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec27420_2864_1_4 P) ec27420_2864_1_49)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec27420_2864_1_4 P) ec27420_2864_1_49)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec27420_2864_1_49 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27420_2864_1_4 P)))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec27420_2864_1_4 P) → @LE.le.{0} Real Real.instLE (ec27420_2864_1_4 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec27420_2864_1_4 P) ec27420_2864_1_49) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec27420_2864_1_4 P) ec27420_2864_1_49 (@Eq.refl.{1} Bool Bool.true)).2

omit hy in
@[reducible] noncomputable def ec27420_2864_1_220 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27420_2864_1_204

omit hy in
@[reducible] noncomputable def ec27420_2864_1_221 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27420_2864_1_204

omit hy in
theorem ec27420_2864_1_222 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec27420_2864_1_4 P) ec27420_2864_1_49)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec27420_2864_1_49 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27420_2864_1_4 P))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec27420_2864_1_218 P).2.1

omit hy in
@[reducible] noncomputable def ec27420_2864_1_224 :
    Nat :=
  ec27420_2864_1_220 (nat_lit 1)

omit hy in
@[reducible] noncomputable def ec27420_2864_1_228 :
    Nat :=
  Nat.mul (nat_lit 594) ec27420_2864_1_215

omit hy in
@[reducible] noncomputable def ec27420_2864_1_232 :
    Nat :=
  ec27420_2864_1_150 ec27420_2864_1_42

omit hy in
@[reducible] noncomputable def ec27420_2864_1_236 :
    Nat :=
  ec27420_2864_1_152 ec27420_2864_1_42

omit hy in
@[reducible] noncomputable def ec27420_2864_1_239 :
    Nat :=
  Nat.add ec27420_2864_1_201 (nat_lit 0)

omit hy in
@[reducible] noncomputable def ec27420_2864_1_241 :
    Nat :=
  Nat.mul (nat_lit 100) ec27420_2864_1_192

omit hy in
@[reducible] noncomputable def ec27420_2864_1_242 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2610577)) ec27420_2864_1_200

omit hy in
@[reducible] noncomputable def ec27420_2864_1_244 :
    Nat :=
  Nat.mul (nat_lit 64) ec27420_2864_1_232

omit hy in
@[reducible] noncomputable def ec27420_2864_1_246 :
    Nat :=
  ec27420_2864_1_221 ec27420_2864_1_28

omit hy in
@[reducible] noncomputable def ec27420_2864_1_249 :
    Nat :=
  Nat.mul (nat_lit 10) ec27420_2864_1_236

omit hy in
@[reducible] noncomputable def ec27420_2864_1_252 :
    Nat :=
  ec27420_2864_1_150 ec27420_2864_1_73

omit hy in
@[reducible] noncomputable def ec27420_2864_1_253 :
    Nat :=
  ec27420_2864_1_220 ec27420_2864_1_28

omit hy in
@[reducible] noncomputable def ec27420_2864_1_254 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 639)) ec27420_2864_1_239

omit hy in
@[reducible] noncomputable def ec27420_2864_1_262 :
    Nat :=
  Nat.mul (nat_lit 64) ec27420_2864_1_252

omit hy in
@[reducible] noncomputable def ec27420_2864_1_263 :
    Nat :=
  ec27420_2864_1_220 ec27420_2864_1_43

omit hy in
@[reducible] noncomputable def ec27420_2864_1_265 :
    Nat :=
  ec27420_2864_1_221 ec27420_2864_1_43

omit hy in
theorem ec27420_2864_1_272 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec27420_2864_1_268 P))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec27420_2864_1_268 P))) (ec27420_2864_1_268 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec27420_2864_1_268 P)

omit hy in
@[reducible] noncomputable def ec27420_2864_1_276 :
    Nat :=
  ec27420_2864_1_220 ec27420_2864_1_88

omit hy in
@[reducible] noncomputable def ec27420_2864_1_279 :
    Nat :=
  ec27420_2864_1_221 ec27420_2864_1_88

omit hy in
@[reducible] noncomputable def ec27420_2864_1_280 :
    Nat :=
  Nat.mul (nat_lit 4) ec27420_2864_1_265

omit hy in
theorem ec27420_2864_1_283 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec27420_2864_1_268 P))) (ec27420_2864_1_268 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec27420_2864_1_272 P).2

omit hy in
@[reducible] noncomputable def ec27420_2864_1_289 :
    Nat :=
  ec27420_2864_1_220 ec27420_2864_1_129

omit hy in
@[reducible] noncomputable def ec27420_2864_1_295 :
    Nat :=
  Nat.mul (nat_lit 4) ec27420_2864_1_279

omit hy in
@[reducible] noncomputable def ec27420_2864_1_302 :
    Nat :=
  ec27420_2864_1_221 ec27420_2864_1_129

omit hy in
@[reducible] noncomputable def ec27420_2864_1_304 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27420_2864_1_301

omit hy in
@[reducible] noncomputable def ec27420_2864_1_306 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27420_2864_1_301

omit hy in
@[reducible] noncomputable def ec27420_2864_1_307 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27420_2864_1_296

omit hy in
@[reducible] noncomputable def ec27420_2864_1_308 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27420_2864_1_296

omit hy in
theorem ec27420_2864_1_311 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec27420_2864_1_278 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27420_2864_1_278 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec27420_2864_1_278 P) → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27420_2864_1_278 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec27420_2864_1_278 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27420_2864_1_278 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec27420_2864_1_278 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27420_2864_1_278 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec27420_2864_1_278 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27420_2864_1_278 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec27420_2864_1_278 P) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27420_2864_1_278 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec27420_2864_1_278 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27420_2864_1_278 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec27420_2864_1_278 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27420_2864_1_278 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec27420_2864_1_278 P) → @LE.le.{0} Real Real.instLE (ec27420_2864_1_278 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27420_2864_1_278 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27420_2864_1_278 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27420_2864_1_278 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27420_2864_1_278 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27420_2864_1_278 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27420_2864_1_278 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27420_2864_1_278 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27420_2864_1_278 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)))))))))))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec27420_2864_1_278 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)

omit hy in
@[reducible] noncomputable def ec27420_2864_1_312 :
    Nat :=
  ec27420_2864_1_304 (nat_lit 1)

omit hy in
@[reducible] noncomputable def ec27420_2864_1_314 :
    Nat :=
  ec27420_2864_1_307 (nat_lit 1)

omit hy in
@[reducible] noncomputable def ec27420_2864_1_317 :
    Nat :=
  ec27420_2864_1_220 ec27420_2864_1_178

omit hy in
@[reducible] noncomputable def ec27420_2864_1_319 :
    Nat :=
  ec27420_2864_1_221 ec27420_2864_1_178

omit hy in
@[reducible] noncomputable def ec27420_2864_1_320 :
    Nat :=
  ec27420_2864_1_306 (nat_lit 1)

omit hy in
@[reducible] noncomputable def ec27420_2864_1_323 :
    Nat :=
  ec27420_2864_1_308 (nat_lit 1)

omit hy in
@[reducible] noncomputable def ec27420_2864_1_325 :
    Nat :=
  Nat.add ec27420_2864_1_183 ec27420_2864_1_241

omit hy in
@[reducible] noncomputable def ec27420_2864_1_327 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec27420_2864_1_312

omit hy in
@[reducible] noncomputable def ec27420_2864_1_328 :
    Nat :=
  ec27420_2864_1_307 ec27420_2864_1_1

omit hy in
@[reducible] noncomputable def ec27420_2864_1_329 :
    Nat :=
  Nat.mul (nat_lit 70) ec27420_2864_1_320

omit hy in
@[reducible] noncomputable def ec27420_2864_1_330 :
    Nat :=
  Nat.add (nat_lit 0) ec27420_2864_1_320

omit hy in
@[reducible] noncomputable def ec27420_2864_1_333 :
    Nat :=
  ec27420_2864_1_308 ec27420_2864_1_1

omit hy in
@[reducible] noncomputable def ec27420_2864_1_335 :
    Nat :=
  ec27420_2864_1_306 ec27420_2864_1_10

omit hy in
theorem ec27420_2864_1_336 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast ec27420_2864_1_285) (@Nat.cast.{0} Real Real.instNatCast (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe ec27420_2864_1_285 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.scale_bounds P).1

omit hy in
theorem ec27420_2864_1_345 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec27420_2864_1_340 P))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec27420_2864_1_340 P))) (ec27420_2864_1_340 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec27420_2864_1_340 P)

omit hy in
@[reducible] noncomputable def ec27420_2864_1_346 :
    Nat :=
  Nat.add ec27420_2864_1_228 ec27420_2864_1_211

omit hy in
@[reducible] noncomputable def ec27420_2864_1_348 :
    Nat :=
  ec27420_2864_1_344 (nat_lit 1)

omit hy in
@[reducible] noncomputable def ec27420_2864_1_349 :
    Nat :=
  ec27420_2864_1_343 (nat_lit 1)

omit hy in
@[reducible] noncomputable def ec27420_2864_1_352 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec27420_2864_1_328

omit hy in
@[reducible] noncomputable def ec27420_2864_1_354 :
    Nat :=
  ec27420_2864_1_308 ec27420_2864_1_45

omit hy in
@[reducible] noncomputable def ec27420_2864_1_355 :
    Nat :=
  Nat.mul (nat_lit 70) ec27420_2864_1_333

omit hy in
@[reducible] noncomputable def ec27420_2864_1_356 :
    Nat :=
  ec27420_2864_1_304 ec27420_2864_1_44

omit hy in
@[reducible] noncomputable def ec27420_2864_1_357 :
    Nat :=
  ec27420_2864_1_306 ec27420_2864_1_44

omit hy in
@[reducible] noncomputable def ec27420_2864_1_359 :
    Nat :=
  Nat.add (nat_lit 0) ec27420_2864_1_333

omit hy in
theorem ec27420_2864_1_360 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec27420_2864_1_340 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec27420_2864_1_345 P).1

omit hy in
@[reducible] noncomputable def ec27420_2864_1_364 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 4611686018427387903929)) ec27420_2864_1_330

omit hy in
@[reducible] noncomputable def ec27420_2864_1_365 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 593)) ec27420_2864_1_325

omit hy in
@[reducible] noncomputable def ec27420_2864_1_367 :
    Nat :=
  ec27420_2864_1_306 ec27420_2864_1_72

omit hy in
@[reducible] noncomputable def ec27420_2864_1_369 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec27420_2864_1_349

omit hy in
@[reducible] noncomputable def ec27420_2864_1_370 :
    Nat :=
  Nat.add ec27420_2864_1_249 ec27420_2864_1_203

omit hy in
@[reducible] noncomputable def ec27420_2864_1_371 :
    Nat :=
  ec27420_2864_1_343 ec27420_2864_1_19

omit hy in
@[reducible] noncomputable def ec27420_2864_1_372 :
    Nat :=
  Nat.add (nat_lit 0) ec27420_2864_1_348

omit hy in
theorem ec27420_2864_1_373 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (b : Real), (@LE.le.{0} Real Real.instLE (ec27420_2864_1_363 P) b → False) → @LT.lt.{0} Real Real.instLT b (ec27420_2864_1_363 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec27420_2864_1_363 P)

omit hy in
@[reducible] noncomputable def ec27420_2864_1_374 :
    Nat :=
  ec27420_2864_1_304 ec27420_2864_1_72

omit hy in
@[reducible] noncomputable def ec27420_2864_1_378 :
    Nat :=
  ec27420_2864_1_307 ec27420_2864_1_89

omit hy in
@[reducible] noncomputable def ec27420_2864_1_379 :
    Nat :=
  Nat.mul (nat_lit 69) ec27420_2864_1_349

omit hy in
@[reducible] noncomputable def ec27420_2864_1_380 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec27420_2864_1_348

omit hy in
@[reducible] noncomputable def ec27420_2864_1_382 :
    Nat :=
  ec27420_2864_1_308 ec27420_2864_1_89

omit hy in
@[reducible] noncomputable def ec27420_2864_1_389 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 7378697629483820646329)) ec27420_2864_1_359

omit hy in
theorem ec27420_2864_1_390 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec27420_2864_1_381 P))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec27420_2864_1_381 P))) (ec27420_2864_1_381 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec27420_2864_1_381 P)

omit hy in
theorem ec27420_2864_1_391 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec27420_2864_1_366 P))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec27420_2864_1_366 P))) (ec27420_2864_1_366 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec27420_2864_1_366 P)

omit hy in
@[reducible] noncomputable def ec27420_2864_1_393 :
    Nat :=
  ec27420_2864_1_6 ec27420_2864_1_346

omit hy in
theorem ec27420_2864_1_394 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec27420_2864_1_366 P))) (ec27420_2864_1_366 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec27420_2864_1_391 P).2

omit hy in
@[reducible] noncomputable def ec27420_2864_1_395 :
    Nat :=
  Nat.mul (nat_lit 100) ec27420_2864_1_374

omit hy in
@[reducible] noncomputable def ec27420_2864_1_396 :
    Nat :=
  Nat.add ec27420_2864_1_216 ec27420_2864_1_262

omit hy in
@[reducible] noncomputable def ec27420_2864_1_397 :
    Nat :=
  ec27420_2864_1_344 ec27420_2864_1_46

omit hy in
@[reducible] noncomputable def ec27420_2864_1_398 :
    Nat :=
  ec27420_2864_1_343 ec27420_2864_1_46

omit hy in
@[reducible] noncomputable def ec27420_2864_1_399 :
    Nat :=
  ec27420_2864_1_308 ec27420_2864_1_141

omit hy in
@[reducible] noncomputable def ec27420_2864_1_400 :
    Nat :=
  ec27420_2864_1_306 ec27420_2864_1_123

omit hy in
@[reducible] noncomputable def ec27420_2864_1_401 :
    Nat :=
  ec27420_2864_1_304 ec27420_2864_1_123

omit hy in
@[reducible] noncomputable def ec27420_2864_1_402 :
    Nat :=
  ec27420_2864_1_307 ec27420_2864_1_141

omit hy in
@[reducible] noncomputable def ec27420_2864_1_403 :
    Nat :=
  Nat.mul (nat_lit 2) ec27420_2864_1_367

omit hy in
@[reducible] noncomputable def ec27420_2864_1_405 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 4095)) ec27420_2864_1_370

omit hy in
@[reducible] noncomputable def ec27420_2864_1_407 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 3486058493422297944109032079359)) ec27420_2864_1_372

omit hy in
@[reducible] noncomputable def ec27420_2864_1_408 :
    Nat :=
  ec27420_2864_1_308 ec27420_2864_1_163

omit hy in
@[reducible] noncomputable def ec27420_2864_1_410 :
    Nat :=
  ec27420_2864_1_344 ec27420_2864_1_91

omit hy in
@[reducible] noncomputable def ec27420_2864_1_411 :
    Nat :=
  ec27420_2864_1_306 ec27420_2864_1_172

omit hy in
@[reducible] noncomputable def ec27420_2864_1_412 :
    Nat :=
  ec27420_2864_1_343 ec27420_2864_1_91

omit hy in
@[reducible] noncomputable def ec27420_2864_1_413 :
    Nat :=
  ec27420_2864_1_307 ec27420_2864_1_163

omit hy in
@[reducible] noncomputable def ec27420_2864_1_415 :
    Nat :=
  Nat.mul (nat_lit 100) ec27420_2864_1_402

omit hy in
@[reducible] noncomputable def ec27420_2864_1_416 :
    Nat :=
  Nat.mul (nat_lit 2) ec27420_2864_1_399

omit hy in
@[reducible] noncomputable def ec27420_2864_1_417 :
    Nat :=
  ec27420_2864_1_304 ec27420_2864_1_172

omit hy in
theorem ec27420_2864_1_418 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec27420_2864_1_388 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27420_2864_1_388 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec27420_2864_1_388 P) → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27420_2864_1_388 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec27420_2864_1_388 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27420_2864_1_388 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec27420_2864_1_388 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27420_2864_1_388 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec27420_2864_1_388 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27420_2864_1_388 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec27420_2864_1_388 P) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27420_2864_1_388 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec27420_2864_1_388 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27420_2864_1_388 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec27420_2864_1_388 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27420_2864_1_388 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec27420_2864_1_388 P) → @LE.le.{0} Real Real.instLE (ec27420_2864_1_388 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27420_2864_1_388 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27420_2864_1_388 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27420_2864_1_388 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27420_2864_1_388 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27420_2864_1_388 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27420_2864_1_388 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27420_2864_1_388 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27420_2864_1_388 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)))))))))))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec27420_2864_1_388 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)

omit hy in
@[reducible] noncomputable def ec27420_2864_1_419 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9)) ec27420_2864_1_396

omit hy in
theorem ec27420_2864_1_422 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (y : Real), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec27420_2864_1_363 P)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec27420_2864_1_363 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec27420_2864_1_363 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 2) y) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_48 (nat_lit 2) (ec27420_2864_1_363 P)

omit hy in
theorem ec27420_2864_1_423 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec27420_2864_1_392 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27420_2864_1_392 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec27420_2864_1_392 P) → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27420_2864_1_392 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec27420_2864_1_392 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27420_2864_1_392 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec27420_2864_1_392 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27420_2864_1_392 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec27420_2864_1_392 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27420_2864_1_392 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec27420_2864_1_392 P) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27420_2864_1_392 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec27420_2864_1_392 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27420_2864_1_392 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec27420_2864_1_392 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27420_2864_1_392 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec27420_2864_1_392 P) → @LE.le.{0} Real Real.instLE (ec27420_2864_1_392 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27420_2864_1_392 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27420_2864_1_392 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27420_2864_1_392 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27420_2864_1_392 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27420_2864_1_392 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27420_2864_1_392 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27420_2864_1_392 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27420_2864_1_392 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)))))))))))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec27420_2864_1_392 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)

omit hy in
@[reducible] noncomputable def ec27420_2864_1_424 :
    Nat :=
  Nat.add ec27420_2864_1_224 ec27420_2864_1_276

omit hy in
@[reducible] noncomputable def ec27420_2864_1_425 :
    Nat :=
  ec27420_2864_1_344 ec27420_2864_1_127

omit hy in
@[reducible] noncomputable def ec27420_2864_1_426 :
    Nat :=
  Nat.mul (nat_lit 100) ec27420_2864_1_410

omit hy in
@[reducible] noncomputable def ec27420_2864_1_427 :
    Nat :=
  ec27420_2864_1_304 ec27420_2864_1_202

omit hy in
@[reducible] noncomputable def ec27420_2864_1_428 :
    Nat :=
  ec27420_2864_1_308 ec27420_2864_1_209

omit hy in
@[reducible] noncomputable def ec27420_2864_1_430 :
    Nat :=
  Nat.mul (nat_lit 1) ec27420_2864_1_412

omit hy in
@[reducible] noncomputable def ec27420_2864_1_431 :
    Nat :=
  Nat.add ec27420_2864_1_253 ec27420_2864_1_263

omit hy in
@[reducible] noncomputable def ec27420_2864_1_432 :
    Nat :=
  ec27420_2864_1_307 ec27420_2864_1_209

omit hy in
@[reducible] noncomputable def ec27420_2864_1_434 :
    Nat :=
  ec27420_2864_1_306 ec27420_2864_1_202

omit hy in
@[reducible] noncomputable def ec27420_2864_1_435 :
    Nat :=
  ec27420_2864_1_343 ec27420_2864_1_127

omit hy in
@[reducible] noncomputable def ec27420_2864_1_438 :
    Nat :=
  ec27420_2864_1_306 ec27420_2864_1_223

omit hy in
@[reducible] noncomputable def ec27420_2864_1_439 :
    Nat :=
  ec27420_2864_1_307 ec27420_2864_1_235

omit hy in
@[reducible] noncomputable def ec27420_2864_1_441 :
    Nat :=
  ec27420_2864_1_343 ec27420_2864_1_168

omit hy in
@[reducible] noncomputable def ec27420_2864_1_443 :
    Nat :=
  ec27420_2864_1_304 ec27420_2864_1_223

omit hy in
@[reducible] noncomputable def ec27420_2864_1_445 :
    Nat :=
  ec27420_2864_1_308 ec27420_2864_1_235

omit hy in
theorem ec27420_2864_1_447 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 850232) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec27420_2864_1_83 ec27420_2864_1_376 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 850232) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 850232) ec27420_2864_1_83 ec27420_2864_1_376) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27420_2864_1_83 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 850232) ec27420_2864_1_83 ec27420_2864_1_376

omit hy in
theorem ec27420_2864_1_448 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec27420_2864_1_83 ec27420_2864_1_376 ec27420_2864_1_83 ec27420_2864_1_376 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 850232) ec27420_2864_1_83 ec27420_2864_1_376

omit hy in
theorem ec27420_2864_1_449 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 850232) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec27420_2864_1_83 ec27420_2864_1_376 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 850232) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec27420_2864_1_83 ec27420_2864_1_376 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 850232) ec27420_2864_1_83 ec27420_2864_1_376

omit hy in
theorem ec27420_2864_1_450 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 850232) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec27420_2864_1_83 ec27420_2864_1_376 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 850232) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 850232) ec27420_2864_1_83 ec27420_2864_1_376) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27420_2864_1_83 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 850232) ec27420_2864_1_83 ec27420_2864_1_376

omit hy in
@[reducible] noncomputable def ec27420_2864_1_451 :
    Nat :=
  Nat.mul (nat_lit 10000) ec27420_2864_1_441

omit hy in
@[reducible] noncomputable def ec27420_2864_1_452 :
    Nat :=
  ec27420_2864_1_304 ec27420_2864_1_245

omit hy in
@[reducible] noncomputable def ec27420_2864_1_455 :
    Nat :=
  ec27420_2864_1_307 ec27420_2864_1_247

omit hy in
theorem ec27420_2864_1_456 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec27420_2864_1_446 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec27420_2864_1_446 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec27420_2864_1_446

omit hy in
@[reducible] noncomputable def ec27420_2864_1_457 :
    Nat :=
  Nat.mul (nat_lit 380) ec27420_2864_1_438

omit hy in
theorem ec27420_2864_1_458 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec27420_2864_1_446 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec27420_2864_1_446 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec27420_2864_1_446

omit hy in
@[reducible] noncomputable def ec27420_2864_1_459 :
    Nat :=
  ec27420_2864_1_308 ec27420_2864_1_247

omit hy in
@[reducible] noncomputable def ec27420_2864_1_460 :
    Nat :=
  Nat.mul (nat_lit 385) ec27420_2864_1_443

omit hy in
theorem ec27420_2864_1_462 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec27420_2864_1_446 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec27420_2864_1_446 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec27420_2864_1_446

omit hy in
@[reducible] noncomputable def ec27420_2864_1_463 :
    Nat :=
  ec27420_2864_1_306 ec27420_2864_1_245

omit hy in
@[reducible] noncomputable def ec27420_2864_1_465 :
    Nat :=
  ec27420_2864_1_344 ec27420_2864_1_196

omit hy in
@[reducible] noncomputable def ec27420_2864_1_467 :
    Nat :=
  Nat.mul (nat_lit 380) ec27420_2864_1_459

omit hy in
@[reducible] noncomputable def ec27420_2864_1_469 :
    Nat :=
  ec27420_2864_1_308 ec27420_2864_1_264

omit hy in
@[reducible] noncomputable def ec27420_2864_1_472 :
    Nat :=
  ec27420_2864_1_306 ec27420_2864_1_258

omit hy in
@[reducible] noncomputable def ec27420_2864_1_473 :
    Nat :=
  ec27420_2864_1_307 ec27420_2864_1_264

omit hy in
@[reducible] noncomputable def ec27420_2864_1_474 :
    Nat :=
  ec27420_2864_1_304 ec27420_2864_1_258

omit hy in
@[reducible] noncomputable def ec27420_2864_1_477 :
    Nat :=
  ec27420_2864_1_344 ec27420_2864_1_231

omit hy in
@[reducible] noncomputable def ec27420_2864_1_478 :
    Nat :=
  ec27420_2864_1_343 ec27420_2864_1_231

omit hy in
@[reducible] noncomputable def ec27420_2864_1_480 :
    Nat :=
  Nat.mul (nat_lit 388) ec27420_2864_1_455

omit hy in
theorem ec27420_2864_1_482 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec27420_2864_1_76 (ec27420_2864_1_409 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec27420_2864_1_76 (ec27420_2864_1_409 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27420_2864_1_76 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_134 (ec27420_2864_1_409 P)

omit hy in
theorem ec27420_2864_1_484 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec27420_2864_1_76 (ec27420_2864_1_409 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec27420_2864_1_76 (ec27420_2864_1_409 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_128 (ec27420_2864_1_409 P)

omit hy in
theorem ec27420_2864_1_485 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec27420_2864_1_76 (ec27420_2864_1_409 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec27420_2864_1_76 (ec27420_2864_1_409 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27420_2864_1_76 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_120 (ec27420_2864_1_409 P)

omit hy in
theorem ec27420_2864_1_486 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec27420_2864_1_76 (ec27420_2864_1_409 P) ec27420_2864_1_76 (ec27420_2864_1_409 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_116 (ec27420_2864_1_409 P)

omit hy in
theorem ec27420_2864_1_487 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec27420_2864_1_56 ec27420_2864_1_433 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec27420_2864_1_56 ec27420_2864_1_433) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27420_2864_1_56 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 680) ec27420_2864_1_56 ec27420_2864_1_433

omit hy in
theorem ec27420_2864_1_489 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec27420_2864_1_56 ec27420_2864_1_433 ec27420_2864_1_56 ec27420_2864_1_433 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 680) ec27420_2864_1_56 ec27420_2864_1_433

omit hy in
@[reducible] noncomputable def ec27420_2864_1_492 :
    Nat :=
  ec27420_2864_1_306 ec27420_2864_1_281

omit hy in
theorem ec27420_2864_1_493 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec27420_2864_1_481 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec27420_2864_1_481 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec27420_2864_1_481

omit hy in
@[reducible] noncomputable def ec27420_2864_1_494 :
    Nat :=
  Nat.add ec27420_2864_1_280 ec27420_2864_1_289

omit hy in
@[reducible] noncomputable def ec27420_2864_1_495 :
    Nat :=
  Nat.mul (nat_lit 300) ec27420_2864_1_478

omit hy in
@[reducible] noncomputable def ec27420_2864_1_496 :
    Nat :=
  ec27420_2864_1_344 ec27420_2864_1_243

omit hy in
theorem ec27420_2864_1_497 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27420_2864_1_490 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27420_2864_1_490 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec27420_2864_1_490 P)

omit hy in
@[reducible] noncomputable def ec27420_2864_1_498 :
    Nat :=
  ec27420_2864_1_307 ec27420_2864_1_275

omit hy in
theorem ec27420_2864_1_499 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec27420_2864_1_481 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec27420_2864_1_481 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec27420_2864_1_481

omit hy in
theorem ec27420_2864_1_501 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27420_2864_1_490 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27420_2864_1_490 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec27420_2864_1_490 P)

omit hy in
@[reducible] noncomputable def ec27420_2864_1_502 :
    Nat :=
  ec27420_2864_1_304 ec27420_2864_1_281

omit hy in
@[reducible] noncomputable def ec27420_2864_1_503 :
    Nat :=
  ec27420_2864_1_308 ec27420_2864_1_275

omit hy in
@[reducible] noncomputable def ec27420_2864_1_504 :
    Nat :=
  ec27420_2864_1_344 ec27420_2864_1_260

omit hy in
@[reducible] noncomputable def ec27420_2864_1_506 :
    Nat :=
  Nat.add ec27420_2864_1_295 ec27420_2864_1_289

omit hy in
@[reducible] noncomputable def ec27420_2864_1_509 :
    Nat :=
  ec27420_2864_1_343 ec27420_2864_1_260

omit hy in
theorem ec27420_2864_1_515 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec27420_2864_1_41 ec27420_2864_1_461 ec27420_2864_1_41 ec27420_2864_1_461 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4000004) ec27420_2864_1_41 ec27420_2864_1_461

omit hy in
@[reducible] noncomputable def ec27420_2864_1_517 :
    Nat :=
  ec27420_2864_1_343 ec27420_2864_1_282

omit hy in
@[reducible] noncomputable def ec27420_2864_1_518 :
    Nat :=
  Nat.add ec27420_2864_1_302 ec27420_2864_1_317

omit hy in
@[reducible] noncomputable def ec27420_2864_1_521 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2)) ec27420_2864_1_506

omit hy in
@[reducible] noncomputable def ec27420_2864_1_523 :
    Nat :=
  ec27420_2864_1_343 ec27420_2864_1_297

omit hy in
@[reducible] noncomputable def ec27420_2864_1_524 :
    Nat :=
  ec27420_2864_1_344 ec27420_2864_1_297

omit hy in
@[reducible] noncomputable def ec27420_2864_1_526 :
    Nat :=
  ec27420_2864_1_15 ec27420_2864_1_518

omit hy in
@[reducible] noncomputable def ec27420_2864_1_527 :
    Nat :=
  Nat.add ec27420_2864_1_254 ec27420_2864_1_405

omit hy in
@[reducible] noncomputable def ec27420_2864_1_529 :
    Nat :=
  ec27420_2864_1_343 ec27420_2864_1_318

omit hy in
@[reducible] noncomputable def ec27420_2864_1_530 :
    Nat :=
  ec27420_2864_1_344 ec27420_2864_1_318

omit hy in
@[reducible] noncomputable def ec27420_2864_1_531 :
    Nat :=
  Nat.add ec27420_2864_1_419 ec27420_2864_1_242

omit hy in
@[reducible] noncomputable def ec27420_2864_1_539 :
    Nat :=
  Nat.add ec27420_2864_1_246 ec27420_2864_1_424

omit hy in
@[reducible] noncomputable def ec27420_2864_1_560 :
    Nat :=
  ec27420_2864_1_15 ec27420_2864_1_539

omit hy in
@[reducible] noncomputable def ec27420_2864_1_571 :
    Nat :=
  Nat.add ec27420_2864_1_395 ec27420_2864_1_329

omit hy in
@[reducible] noncomputable def ec27420_2864_1_574 :
    Nat :=
  Nat.add ec27420_2864_1_319 ec27420_2864_1_431

omit hy in
@[reducible] noncomputable def ec27420_2864_1_576 :
    Nat :=
  Nat.add ec27420_2864_1_356 ec27420_2864_1_401

omit hy in
@[reducible] noncomputable def ec27420_2864_1_582 :
    Nat :=
  Nat.add ec27420_2864_1_327 ec27420_2864_1_434

omit hy in
@[reducible] noncomputable def ec27420_2864_1_583 :
    Nat :=
  Nat.add ec27420_2864_1_417 ec27420_2864_1_357

omit hy in
@[reducible] noncomputable def ec27420_2864_1_584 :
    Nat :=
  Nat.add ec27420_2864_1_415 ec27420_2864_1_355

omit hy in
@[reducible] noncomputable def ec27420_2864_1_587 :
    Nat :=
  ec27420_2864_1_15 ec27420_2864_1_574

omit hy in
@[reducible] noncomputable def ec27420_2864_1_595 :
    Nat :=
  Nat.add ec27420_2864_1_378 ec27420_2864_1_413

omit hy in
@[reducible] noncomputable def ec27420_2864_1_597 :
    Nat :=
  ec27420_2864_1_0 ec27420_2864_1_582

omit hy in
@[reducible] noncomputable def ec27420_2864_1_598 :
    Nat :=
  ec27420_2864_1_23 ec27420_2864_1_583

omit hy in
@[reducible] noncomputable def ec27420_2864_1_600 :
    Nat :=
  Nat.add ec27420_2864_1_314 ec27420_2864_1_480

omit hy in
@[reducible] noncomputable def ec27420_2864_1_601 :
    Nat :=
  Nat.add ec27420_2864_1_425 ec27420_2864_1_380

omit hy in
@[reducible] noncomputable def ec27420_2864_1_602 :
    Nat :=
  Nat.add ec27420_2864_1_369 ec27420_2864_1_425

omit hy in
@[reducible] noncomputable def ec27420_2864_1_603 :
    Nat :=
  Nat.add ec27420_2864_1_352 ec27420_2864_1_445

omit hy in
@[reducible] noncomputable def ec27420_2864_1_604 :
    Nat :=
  Nat.add ec27420_2864_1_379 ec27420_2864_1_426

omit hy in
@[reducible] noncomputable def ec27420_2864_1_605 :
    Nat :=
  Nat.add ec27420_2864_1_432 ec27420_2864_1_382

omit hy in
@[reducible] noncomputable def ec27420_2864_1_606 :
    Nat :=
  Nat.add ec27420_2864_1_498 ec27420_2864_1_323

omit hy in
@[reducible] noncomputable def ec27420_2864_1_607 :
    Nat :=
  ec27420_2864_1_23 ec27420_2864_1_600

omit hy in
@[reducible] noncomputable def ec27420_2864_1_608 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 188979609598)) ec27420_2864_1_602

omit hy in
@[reducible] noncomputable def ec27420_2864_1_609 :
    Nat :=
  ec27420_2864_1_23 ec27420_2864_1_605

omit hy in
@[reducible] noncomputable def ec27420_2864_1_610 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 196607)) ec27420_2864_1_604

omit hy in
@[reducible] noncomputable def ec27420_2864_1_611 :
    Nat :=
  ec27420_2864_1_20 ec27420_2864_1_603

omit hy in
@[reducible] noncomputable def ec27420_2864_1_613 :
    Nat :=
  ec27420_2864_1_23 ec27420_2864_1_606

omit hy in
@[reducible] noncomputable def ec27420_2864_1_616 :
    Nat :=
  Nat.add ec27420_2864_1_398 ec27420_2864_1_477

omit hy in
@[reducible] noncomputable def ec27420_2864_1_617 :
    Nat :=
  Nat.add ec27420_2864_1_457 ec27420_2864_1_411

omit hy in
@[reducible] noncomputable def ec27420_2864_1_618 :
    Nat :=
  Nat.add ec27420_2864_1_427 ec27420_2864_1_438

omit hy in
@[reducible] noncomputable def ec27420_2864_1_619 :
    Nat :=
  Nat.add ec27420_2864_1_472 ec27420_2864_1_400

omit hy in
@[reducible] noncomputable def ec27420_2864_1_620 :
    Nat :=
  Nat.add ec27420_2864_1_435 ec27420_2864_1_442

omit hy in
@[reducible] noncomputable def ec27420_2864_1_622 :
    Nat :=
  ec27420_2864_1_0 ec27420_2864_1_618

omit hy in
@[reducible] noncomputable def ec27420_2864_1_623 :
    Nat :=
  ec27420_2864_1_23 ec27420_2864_1_617

omit hy in
@[reducible] noncomputable def ec27420_2864_1_624 :
    Nat :=
  ec27420_2864_1_5 ec27420_2864_1_616

omit hy in
@[reducible] noncomputable def ec27420_2864_1_625 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 188979609599)) ec27420_2864_1_620

omit hy in
@[reducible] noncomputable def ec27420_2864_1_626 :
    Nat :=
  Nat.add ec27420_2864_1_439 ec27420_2864_1_459

omit hy in
@[reducible] noncomputable def ec27420_2864_1_627 :
    Nat :=
  Nat.add ec27420_2864_1_503 ec27420_2864_1_408

omit hy in
@[reducible] noncomputable def ec27420_2864_1_628 :
    Nat :=
  Nat.add ec27420_2864_1_467 ec27420_2864_1_428

omit hy in
@[reducible] noncomputable def ec27420_2864_1_631 :
    Nat :=
  ec27420_2864_1_23 ec27420_2864_1_628

omit hy in
@[reducible] noncomputable def ec27420_2864_1_632 :
    Nat :=
  ec27420_2864_1_20 ec27420_2864_1_626

omit hy in
@[reducible] noncomputable def ec27420_2864_1_633 :
    Nat :=
  Nat.add ec27420_2864_1_371 ec27420_2864_1_530

omit hy in
@[reducible] noncomputable def ec27420_2864_1_635 :
    Nat :=
  Nat.add ec27420_2864_1_502 ec27420_2864_1_460

omit hy in
@[reducible] noncomputable def ec27420_2864_1_636 :
    Nat :=
  Nat.add ec27420_2864_1_495 ec27420_2864_1_465

omit hy in
@[reducible] noncomputable def ec27420_2864_1_637 :
    Nat :=
  ec27420_2864_1_5 ec27420_2864_1_633

omit hy in
@[reducible] noncomputable def ec27420_2864_1_638 :
    Nat :=
  Nat.add ec27420_2864_1_523 ec27420_2864_1_430

omit hy in
@[reducible] noncomputable def ec27420_2864_1_639 :
    Nat :=
  Nat.add ec27420_2864_1_474 ec27420_2864_1_492

omit hy in
@[reducible] noncomputable def ec27420_2864_1_640 :
    Nat :=
  Nat.add ec27420_2864_1_451 ec27420_2864_1_504

omit hy in
@[reducible] noncomputable def ec27420_2864_1_642 :
    Nat :=
  ec27420_2864_1_23 ec27420_2864_1_635

omit hy in
@[reducible] noncomputable def ec27420_2864_1_643 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 65535)) ec27420_2864_1_636

omit hy in
@[reducible] noncomputable def ec27420_2864_1_644 :
    Nat :=
  Nat.add ec27420_2864_1_576 ec27420_2864_1_335

omit hy in
@[reducible] noncomputable def ec27420_2864_1_646 :
    Nat :=
  Nat.add ec27420_2864_1_364 ec27420_2864_1_571

omit hy in
@[reducible] noncomputable def ec27420_2864_1_647 :
    Nat :=
  ec27420_2864_1_5 ec27420_2864_1_640

omit hy in
@[reducible] noncomputable def ec27420_2864_1_648 :
    Nat :=
  ec27420_2864_1_23 ec27420_2864_1_639

omit hy in
@[reducible] noncomputable def ec27420_2864_1_649 :
    Nat :=
  Nat.add ec27420_2864_1_509 ec27420_2864_1_496

omit hy in
@[reducible] noncomputable def ec27420_2864_1_655 :
    Nat :=
  ec27420_2864_1_23 ec27420_2864_1_644

omit hy in
@[reducible] noncomputable def ec27420_2864_1_662 :
    Nat :=
  ec27420_2864_1_5 ec27420_2864_1_649

omit hy in
@[reducible] noncomputable def ec27420_2864_1_663 :
    Nat :=
  Nat.add ec27420_2864_1_521 ec27420_2864_1_494

omit hy in
@[reducible] noncomputable def ec27420_2864_1_664 :
    Nat :=
  Nat.add ec27420_2864_1_595 ec27420_2864_1_354

omit hy in
@[reducible] noncomputable def ec27420_2864_1_666 :
    Nat :=
  Nat.add ec27420_2864_1_389 ec27420_2864_1_584

omit hy in
@[reducible] noncomputable def ec27420_2864_1_667 :
    Nat :=
  ec27420_2864_1_23 ec27420_2864_1_664

omit hy in
@[reducible] noncomputable def ec27420_2864_1_669 :
    Nat :=
  Nat.add ec27420_2864_1_529 ec27420_2864_1_517

omit hy in
theorem ec27420_2864_1_671 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec27420_2864_1_83 ec27420_2864_1_376 ec27420_2864_1_51 ec27420_2864_1_267 :=
  ec27420_2864_1_449 ec27420_2864_1_51 ec27420_2864_1_38 ec27420_2864_1_267 ec27420_2864_1_448

omit hy in
@[reducible] noncomputable def ec27420_2864_1_674 :
    Nat :=
  Nat.add ec27420_2864_1_407 ec27420_2864_1_625

omit hy in
@[reducible] noncomputable def ec27420_2864_1_677 :
    Nat :=
  Nat.add ec27420_2864_1_452 ec27420_2864_1_619

omit hy in
@[reducible] noncomputable def ec27420_2864_1_678 :
    Nat :=
  Nat.add ec27420_2864_1_526 ec27420_2864_1_587

omit hy in
@[reducible] noncomputable def ec27420_2864_1_680 :
    Nat :=
  ec27420_2864_1_23 ec27420_2864_1_677

omit hy in
@[reducible] noncomputable def ec27420_2864_1_683 :
    Nat :=
  Nat.add ec27420_2864_1_638 ec27420_2864_1_397

omit hy in
theorem ec27420_2864_1_684 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec27420_2864_1_56 ec27420_2864_1_433 ec27420_2864_1_25 ec27420_2864_1_162 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 680) ec27420_2864_1_56 ec27420_2864_1_433 ec27420_2864_1_25 ec27420_2864_1_277 ec27420_2864_1_162 ec27420_2864_1_489

omit hy in
@[reducible] noncomputable def ec27420_2864_1_685 :
    Nat :=
  Nat.add ec27420_2864_1_473 ec27420_2864_1_627

omit hy in
@[reducible] noncomputable def ec27420_2864_1_686 :
    Nat :=
  ec27420_2864_1_5 ec27420_2864_1_683

omit hy in
@[reducible] noncomputable def ec27420_2864_1_687 :
    Nat :=
  ec27420_2864_1_23 ec27420_2864_1_685

omit hy in
theorem ec27420_2864_1_689 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec27420_2864_1_41 ec27420_2864_1_461 ec27420_2864_1_3 ec27420_2864_1_180 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4000004) ec27420_2864_1_41 ec27420_2864_1_461 ec27420_2864_1_3 ec27420_2864_1_310 ec27420_2864_1_180 ec27420_2864_1_515

omit hy in
@[reducible] noncomputable def ec27420_2864_1_692 :
    Nat :=
  Nat.add ec27420_2864_1_613 ec27420_2864_1_607

omit hy in
@[reducible] noncomputable def ec27420_2864_1_693 :
    Nat :=
  Nat.add ec27420_2864_1_598 ec27420_2864_1_623

omit hy in
@[reducible] noncomputable def ec27420_2864_1_696 :
    Nat :=
  Nat.add ec27420_2864_1_669 ec27420_2864_1_524

omit hy in
@[reducible] noncomputable def ec27420_2864_1_697 :
    Nat :=
  Nat.add ec27420_2864_1_560 ec27420_2864_1_663

omit hy in
@[reducible] noncomputable def ec27420_2864_1_699 :
    Nat :=
  Nat.add ec27420_2864_1_609 ec27420_2864_1_631

omit hy in
@[reducible] noncomputable def ec27420_2864_1_700 :
    Nat :=
  ec27420_2864_1_5 ec27420_2864_1_696

omit hy in
theorem ec27420_2864_1_706 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec27420_2864_1_83 ec27420_2864_1_376 ec27420_2864_1_13 ec27420_2864_1_143 :=
  ec27420_2864_1_449 ec27420_2864_1_13 ec27420_2864_1_62 ec27420_2864_1_143 ec27420_2864_1_671

omit hy in
@[reducible] noncomputable def ec27420_2864_1_710 :
    Nat :=
  Nat.add ec27420_2864_1_647 ec27420_2864_1_637

omit hy in
@[reducible] noncomputable def ec27420_2864_1_711 :
    Nat :=
  Nat.add ec27420_2864_1_648 ec27420_2864_1_642

omit hy in
@[reducible] noncomputable def ec27420_2864_1_713 :
    Nat :=
  Nat.add ec27420_2864_1_643 ec27420_2864_1_662

omit hy in
@[reducible] noncomputable def ec27420_2864_1_715 :
    Nat :=
  Nat.add ec27420_2864_1_610 ec27420_2864_1_674

omit hy in
@[reducible] noncomputable def ec27420_2864_1_716 :
    Nat :=
  Nat.add ec27420_2864_1_680 ec27420_2864_1_597

omit hy in
@[reducible] noncomputable def ec27420_2864_1_719 :
    Nat :=
  Nat.add ec27420_2864_1_608 ec27420_2864_1_686

omit hy in
@[reducible] noncomputable def ec27420_2864_1_720 :
    Nat :=
  Nat.add ec27420_2864_1_687 ec27420_2864_1_611

omit hy in
@[reducible] noncomputable def ec27420_2864_1_725 :
    Nat :=
  Nat.add ec27420_2864_1_622 ec27420_2864_1_693

omit hy in
@[reducible] noncomputable def ec27420_2864_1_728 :
    Nat :=
  Nat.add ec27420_2864_1_624 ec27420_2864_1_700

omit hy in
@[reducible] noncomputable def ec27420_2864_1_730 :
    Nat :=
  Nat.add ec27420_2864_1_632 ec27420_2864_1_699

omit hy in
@[reducible] noncomputable def ec27420_2864_1_738 :
    Nat :=
  Nat.add ec27420_2864_1_655 ec27420_2864_1_716

omit hy in
@[reducible] noncomputable def ec27420_2864_1_742 :
    Nat :=
  Nat.add ec27420_2864_1_667 ec27420_2864_1_720

omit hy in
@[reducible] noncomputable def ec27420_2864_1_747 :
    Nat :=
  Nat.add ec27420_2864_1_646 ec27420_2864_1_725

omit hy in
@[reducible] noncomputable def ec27420_2864_1_761 :
    Nat :=
  Nat.add ec27420_2864_1_666 ec27420_2864_1_730

omit hy in
@[reducible] noncomputable def ec27420_2864_1_762 :
    Nat :=
  Nat.add ec27420_2864_1_713 ec27420_2864_1_710

omit hy in
@[reducible] noncomputable def ec27420_2864_1_793 :
    Nat :=
  Nat.add ec27420_2864_1_728 ec27420_2864_1_719

omit hy in
@[reducible] noncomputable def ec27420_2864_1_794 :
    Nat :=
  Nat.add ec27420_2864_1_692 ec27420_2864_1_742

omit hy in
@[reducible] noncomputable def ec27420_2864_1_796 :
    Nat :=
  Nat.add ec27420_2864_1_711 ec27420_2864_1_738

omit hy in
@[reducible] noncomputable def ec27420_2864_1_812 :
    Nat :=
  Nat.add ec27420_2864_1_715 ec27420_2864_1_762

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Eff_External
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0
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


@[reducible] noncomputable def ec23517_9587_1_0 :
    {β : Type} → [OAI.NumberTheory.Transcendence.Effective.ERep.{1} (List.{0} Nat)] → [OAI.NumberTheory.Transcendence.Effective.ERep.{1} β] → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (Prod.{0, 0} (List.{0} Nat) β) :=
  @OAI.NumberTheory.Transcendence.Effective.repProd.{0, 0} (List.{0} Nat)

@[reducible] noncomputable def ec23517_9587_1_1 :
    {β : Type} → Prod.{0, 0} (List.{0} Nat) β → List.{0} Nat :=
  @Prod.fst.{0, 0} (List.{0} Nat)

@[reducible] noncomputable def ec23517_9587_1_2 :
    {β : Type} → List.{0} Nat → β → Prod.{0, 0} (List.{0} Nat) β :=
  @Prod.mk.{0, 0} (List.{0} Nat)

@[reducible] noncomputable def ec23517_9587_1_3 :
    OAI.NumberTheory.Transcendence.Effective.ERep.{1} (List.{0} Nat) :=
  @OAI.NumberTheory.Transcendence.Effective.repList.{0} Nat OAI.NumberTheory.Transcendence.Effective.repNat

@[reducible] noncomputable def ec23517_9587_1_4 :
    {β : Type} → Prod.{0, 0} (List.{0} Nat) β → β :=
  @Prod.snd.{0, 0} (List.{0} Nat)

@[reducible] noncomputable def ec23517_9587_1_5 :
    Zero.{0} Nat :=
  @MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass

@[reducible] noncomputable def ec23517_9587_1_6 :
    Nat → Nat → Prop :=
  @LT.lt.{0} Nat instLTNat

@[reducible] noncomputable def ec23517_9587_1_8 :
    AddZeroClass.{0} Nat :=
  @AddMonoid.toAddZeroClass.{0} Nat Nat.instAddMonoid

@[reducible] noncomputable def ec23517_9587_1_9 :
    Type → Type :=
  Prod.{0, 0} (List.{0} Nat)

@[reducible] noncomputable def ec23517_9587_1_11 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here) OAI.NumberTheory.Transcendence.Effective.EProg.here

@[reducible] noncomputable def ec23517_9587_1_12 :
    List.{0} Nat → OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.getE.{1} (List.{0} Nat) ec23517_9587_1_3

@[reducible] noncomputable def ec23517_9587_1_13 :
    List.{0} Nat → Nat → Prop :=
  @Membership.mem.{0, 0} Nat (List.{0} Nat) (@List.instMembership.{0} Nat)

@[reducible] noncomputable def ec23517_9587_1_15 :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.eAll.{2} Type fun (α : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{1} (OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α] ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{1} (List.{0} α) (@OAI.NumberTheory.Transcendence.Effective.repList.{0} α inst) (@List.nil.{0} α)

@[reducible] noncomputable def ec23517_9587_1_17 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  @OAI.NumberTheory.Transcendence.Effective.Can.prog ec23517_9587_1_15 OAI.NumberTheory.Transcendence.Effective.can_list_nil.{0}

@[reducible] noncomputable def ec23517_9587_1_19 :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.eAll.{1} Nat fun (n : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{1} (Fin n → Nat) (@OAI.NumberTheory.Transcendence.Effective.repFun.{1, 0} (Fin n) (fun (self : Fin n) ↦ Nat) (OAI.NumberTheory.Transcendence.Effective.repFin n) fun (x : Fin n) ↦ OAI.NumberTheory.Transcendence.Effective.repNat) (@Fin.val n)

@[reducible] noncomputable def ec23517_9587_1_20 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  @OAI.NumberTheory.Transcendence.Effective.Can.prog ec23517_9587_1_19 OAI.NumberTheory.Transcendence.Effective.can_fin_val

@[reducible] noncomputable def ec23517_9587_1_21 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.app ec23517_9587_1_20 (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here)

@[reducible] noncomputable def ec23517_9587_1_22 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.lift ec23517_9587_1_21

@[reducible] noncomputable def ec23517_9587_1_23 :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.eAll.{2} Type fun (α : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{1} (OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α] ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{1} (α → List.{0} α → List.{0} α) (@OAI.NumberTheory.Transcendence.Effective.repFun.{1, 0} α (fun (head : α) ↦ List.{0} α → List.{0} α) inst fun (x : α) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun.{1, 0} (List.{0} α) (fun (tail : List.{0} α) ↦ List.{0} α) (@OAI.NumberTheory.Transcendence.Effective.repList.{0} α inst) fun (x : List.{0} α) ↦ @OAI.NumberTheory.Transcendence.Effective.repList.{0} α inst) (@List.cons.{0} α)

@[reducible] noncomputable def ec23517_9587_1_24 :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.eAll.{2} Type fun (α : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{2} Type fun (β : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{1} (OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{1} (OAI.NumberTheory.Transcendence.Effective.ERep.{1} β) fun [inst_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{1} β] ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{1} (Prod.{0, 0} α β → α) (@OAI.NumberTheory.Transcendence.Effective.repFun.{1, 0} (Prod.{0, 0} α β) (fun (self : Prod.{0, 0} α β) ↦ α) (@OAI.NumberTheory.Transcendence.Effective.repProd.{0, 0} α β inst inst_1) fun (x : Prod.{0, 0} α β) ↦ inst) (@Prod.fst.{0, 0} α β)

@[reducible] noncomputable def ec23517_9587_1_25 :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.eAll.{2} Type fun (α : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{2} Type fun (β : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{1} (OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{1} (OAI.NumberTheory.Transcendence.Effective.ERep.{1} β) fun [inst_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{1} β] ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{1} (Prod.{0, 0} α β → β) (@OAI.NumberTheory.Transcendence.Effective.repFun.{1, 0} (Prod.{0, 0} α β) (fun (self : Prod.{0, 0} α β) ↦ β) (@OAI.NumberTheory.Transcendence.Effective.repProd.{0, 0} α β inst inst_1) fun (x : Prod.{0, 0} α β) ↦ inst_1) (@Prod.snd.{0, 0} α β)

@[reducible] noncomputable def ec23517_9587_1_26 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  @OAI.NumberTheory.Transcendence.Effective.Can.prog ec23517_9587_1_23 OAI.NumberTheory.Transcendence.Effective.can_list_cons.{0}

@[reducible] noncomputable def ec23517_9587_1_30 :
    OAI.NumberTheory.Transcendence.Effective.EProg → OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.app ec23517_9587_1_26

@[reducible] noncomputable def ec23517_9587_1_33 :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.eAll.{2} Type fun (α : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{2} Type fun (β : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{1} (OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{1} (OAI.NumberTheory.Transcendence.Effective.ERep.{1} β) fun [inst_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{1} β] ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{1} (α → β → Prod.{0, 0} α β) (@OAI.NumberTheory.Transcendence.Effective.repFun.{1, 0} α (fun (fst : α) ↦ β → Prod.{0, 0} α β) inst fun (x : α) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun.{1, 0} β (fun (snd : β) ↦ Prod.{0, 0} α β) inst_1 fun (x : β) ↦ @OAI.NumberTheory.Transcendence.Effective.repProd.{0, 0} α β inst inst_1) (@Prod.mk.{0, 0} α β)

@[reducible] noncomputable def ec23517_9587_1_34 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  @OAI.NumberTheory.Transcendence.Effective.Can.prog ec23517_9587_1_33 OAI.NumberTheory.Transcendence.Effective.can_pair.{0, 0}

@[reducible] noncomputable def ec23517_9587_1_36 :
    OAI.NumberTheory.Transcendence.Effective.EProg → OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.app ec23517_9587_1_34

@[reducible] noncomputable def ec23517_9587_1_37 :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.eAll.{2} Type fun (α : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{2} Type fun (β : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{1} (OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{1} (OAI.NumberTheory.Transcendence.Effective.ERep.{1} β) fun [inst_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{1} β] ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{1} ((α → β) → List.{0} α → List.{0} β) (@OAI.NumberTheory.Transcendence.Effective.repFun.{1, 0} (α → β) (fun (f : α → β) ↦ List.{0} α → List.{0} β) (@OAI.NumberTheory.Transcendence.Effective.repFun.{1, 0} α (fun (a : α) ↦ β) inst fun (x : α) ↦ inst_1) fun (x : α → β) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun.{1, 0} (List.{0} α) (fun (l : List.{0} α) ↦ List.{0} β) (@OAI.NumberTheory.Transcendence.Effective.repList.{0} α inst) fun (x : List.{0} α) ↦ @OAI.NumberTheory.Transcendence.Effective.repList.{0} β inst_1) (@List.map.{0, 0} α β)

@[reducible] noncomputable def ec23517_9587_1_39 :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.eAll.{2} Type fun (α : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{1} (OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α] ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{1} (List.{0} α → List.{0} α → List.{0} α) (@OAI.NumberTheory.Transcendence.Effective.repFun.{1, 0} (List.{0} α) (fun (l : List.{0} α) ↦ List.{0} α → List.{0} α) (@OAI.NumberTheory.Transcendence.Effective.repList.{0} α inst) fun (x : List.{0} α) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun.{1, 0} (List.{0} α) (fun (l' : List.{0} α) ↦ List.{0} α) (@OAI.NumberTheory.Transcendence.Effective.repList.{0} α inst) fun (x : List.{0} α) ↦ @OAI.NumberTheory.Transcendence.Effective.repList.{0} α inst) fun (l l' : List.{0} α) ↦ @HAppend.hAppend.{0, 0, 0} (List.{0} α) (List.{0} α) (List.{0} α) (@instHAppendOfAppend.{0} (List.{0} α) (@List.instAppend.{0} α)) l l'

@[reducible] noncomputable def ec23517_9587_1_40 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  @OAI.NumberTheory.Transcendence.Effective.Can.prog ec23517_9587_1_39 OAI.NumberTheory.Transcendence.Effective.can_list_append_notation.{0}

@[reducible] noncomputable def ec23517_9587_1_41 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.app ec23517_9587_1_40 (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here)

@[reducible] noncomputable def ec23517_9587_1_42 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  ec23517_9587_1_36 ec23517_9587_1_17

@[reducible] noncomputable def ec23517_9587_1_43 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.app ec23517_9587_1_41 OAI.NumberTheory.Transcendence.Effective.EProg.here

@[reducible] noncomputable def ec23517_9587_1_44 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  ec23517_9587_1_30 ec23517_9587_1_22

@[reducible] noncomputable def ec23517_9587_1_45 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.lam ec23517_9587_1_43

@[reducible] noncomputable def ec23517_9587_1_46 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.lam ec23517_9587_1_45

@[reducible] noncomputable def ec23517_9587_1_47 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.lam ec23517_9587_1_46

@[reducible] noncomputable def ec23517_9587_1_48 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.app ec23517_9587_1_42 ec23517_9587_1_11

@[reducible] noncomputable def ec23517_9587_1_49 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.lam ec23517_9587_1_47

@[reducible] noncomputable def ec23517_9587_1_51 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  ec23517_9587_1_30 ec23517_9587_1_48

@[reducible] noncomputable def ec23517_9587_1_52 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.app ec23517_9587_1_51 ec23517_9587_1_17

@[reducible] noncomputable def ec23517_9587_1_53 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.lam ec23517_9587_1_52

@[reducible] noncomputable def ec23517_9587_1_70.{u_1} :
    (R : Type u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R → R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R) ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{u_1 + 1} R h

@[reducible] noncomputable def ec23517_9587_1_71 :
    (α : Type) → ec23517_9587_1_9 α → List.{0} (ec23517_9587_1_9 α) → List.{0} (ec23517_9587_1_9 α) :=
  fun (α : Type) ↦ @List.cons.{0} (ec23517_9587_1_9 α)

@[reducible] noncomputable def ec23517_9587_1_72 :
    (α : Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → α → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{1} α h

@[reducible] noncomputable def ec23517_9587_1_73.{u_1} :
    (R : Type u_1) → CommSemiring.{u_1} R → Semiring.{u_1} R :=
  fun (R : Type u_1) (h : CommSemiring.{u_1} R) ↦ @CommSemiring.toSemiring.{u_1} R h

@[reducible] noncomputable def ec23517_9587_1_74 :
    (α : Type) → ec23517_9587_1_9 α → ec23517_9587_1_9 α → Prop :=
  fun (α : Type) ↦ @Eq.{1} (ec23517_9587_1_9 α)

@[reducible] noncomputable def ec23517_9587_1_75.{u_1} :
    (R : Type u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R → (R → OAI.NumberTheory.Transcendence.Effective.ETask) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R) ↦ @OAI.NumberTheory.Transcendence.Effective.eInput.{u_1 + 1} R h

@[reducible] noncomputable def ec23517_9587_1_76 :
    (α : Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → (α → Prop) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) ↦ @OAI.NumberTheory.Transcendence.Effective.eFind.{1} α h

@[reducible] noncomputable def ec23517_9587_1_77 :
    (α : Type) → {γ : Type} → [self : Membership.{0, 0} (ec23517_9587_1_9 α) γ] → γ → ec23517_9587_1_9 α → Prop :=
  fun (α : Type) ↦ @Membership.mem.{0, 0} (ec23517_9587_1_9 α)

@[reducible] noncomputable def ec23517_9587_1_78 :
    (α : Type) → Membership.{0, 0} (ec23517_9587_1_9 α) (List.{0} (ec23517_9587_1_9 α)) :=
  fun (α : Type) ↦ @List.instMembership.{0} (ec23517_9587_1_9 α)

@[reducible] noncomputable def ec23517_9587_1_79 :
    (α : Type) → Append.{0} (List.{0} (ec23517_9587_1_9 α)) :=
  fun (α : Type) ↦ @List.instAppend.{0} (ec23517_9587_1_9 α)

@[reducible] noncomputable def ec23517_9587_1_81 :
    (α : Type) → List.{0} (ec23517_9587_1_9 α) :=
  fun (α : Type) ↦ @List.nil.{0} (ec23517_9587_1_9 α)

@[reducible] noncomputable def ec23517_9587_1_82 :
    (α : Type) → α → Prod.{0, 0} (List.{0} Nat) α :=
  fun (α : Type) ↦ @ec23517_9587_1_2 α (@List.nil.{0} Nat)

@[reducible] noncomputable def ec23517_9587_1_83 :
    (α : Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (Prod.{0, 0} (List.{0} Nat) α) :=
  fun (α : Type) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) ↦ @ec23517_9587_1_0 α ec23517_9587_1_3 h

@[reducible] noncomputable def ec23517_9587_1_84 :
    (n : Nat) → Fin n → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (n : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{1} (Fin n) (OAI.NumberTheory.Transcendence.Effective.repFin n)

@[reducible] noncomputable def ec23517_9587_1_85 :
    (α : Type) → (ec23517_9587_1_9 α → ec23517_9587_1_9 α) → List.{0} (ec23517_9587_1_9 α) → List.{0} (ec23517_9587_1_9 α) :=
  fun (α : Type) ↦ @List.map.{0, 0} (ec23517_9587_1_9 α) (ec23517_9587_1_9 α)

@[reducible] noncomputable def ec23517_9587_1_86.{u_1} :
    (R : Type u_1) → (h : CommSemiring.{u_1} R) → (n : Nat) → @RingHom.{u_1, u_1} R (@MvPolynomial.{0, u_1} (Fin n) R h) (@Semiring.toNonAssocSemiring.{u_1} R (@CommSemiring.toSemiring.{u_1} R h)) (@AddMonoidAlgebra.nonAssocSemiring.{u_1, 0} R (@Finsupp.{0, 0} (Fin n) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{u_1} R h) (@Finsupp.instAddZeroClass.{0, 0} (Fin n) Nat (@AddMonoid.toAddZeroClass.{0} Nat Nat.instAddMonoid))) :=
  fun (R : Type u_1) (h : CommSemiring.{u_1} R) (n : Nat) ↦ @MvPolynomial.C.{u_1, 0} R (Fin n) h

@[reducible] noncomputable def ec23517_9587_1_87.{u_1} :
    (R : Type u_1) → (h : CommSemiring.{u_1} R) → (n : Nat) → Fin n → @MvPolynomial.{0, u_1} (Fin n) R h :=
  fun (R : Type u_1) (h : CommSemiring.{u_1} R) (n : Nat) ↦ @MvPolynomial.X.{u_1, 0} R (Fin n) h

@[reducible] noncomputable def ec23517_9587_1_88.{u_1} :
    (R : Type u_1) → CommSemiring.{u_1} R → NonAssocSemiring.{u_1} R :=
  fun (R : Type u_1) (h : CommSemiring.{u_1} R) ↦ @Semiring.toNonAssocSemiring.{u_1} R (ec23517_9587_1_73.{u_1} R h)

@[reducible] noncomputable def ec23517_9587_1_89.{u_1} :
    (R : Type u_1) → (h : CommSemiring.{u_1} R) → (n : Nat) → @MvPolynomial.{0, u_1} (Fin n) R h → @MvPolynomial.{0, u_1} (Fin n) R h → Prop :=
  fun (R : Type u_1) (h : CommSemiring.{u_1} R) (n : Nat) ↦ @Eq.{u_1 + 1} (@MvPolynomial.{0, u_1} (Fin n) R h)

@[reducible] noncomputable def ec23517_9587_1_91.{u_1} :
    (R : Type u_1) → CommSemiring.{u_1} R → Nat → R → Type u_1 :=
  fun (R : Type u_1) (h : CommSemiring.{u_1} R) (n : Nat) (x : R) ↦ @MvPolynomial.{0, u_1} (Fin n) R h

@[reducible] noncomputable def ec23517_9587_1_94.{u_1} :
    (α : Type) → (R : Type u_1) → (h : CommSemiring.{u_1} R) → (α → R) → (n : Nat) → OAI.NumberTheory.Transcendence.Effective.PolyCode α → @MvPolynomial.{0, u_1} (Fin n) R h :=
  fun (α : Type) (R : Type u_1) (h : CommSemiring.{u_1} R) (dec : α → R) (n : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.decodePoly.{u_1} α R h dec n

@[reducible] noncomputable def ec23517_9587_1_95 :
    (α : Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → ec23517_9587_1_9 α → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{1} (ec23517_9587_1_9 α) (ec23517_9587_1_83 α h)

@[reducible] noncomputable def ec23517_9587_1_96 :
    (α : Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (List.{0} (ec23517_9587_1_9 α)) :=
  fun (α : Type) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) ↦ @OAI.NumberTheory.Transcendence.Effective.repList.{0} (ec23517_9587_1_9 α) (ec23517_9587_1_83 α h)

@[reducible] noncomputable def ec23517_9587_1_99 :
    (α : Type) → OAI.NumberTheory.Transcendence.Effective.PolyCode α → ec23517_9587_1_9 α → Prop :=
  fun (α : Type) ↦ @ec23517_9587_1_77 α (OAI.NumberTheory.Transcendence.Effective.PolyCode α) (ec23517_9587_1_78 α)

@[reducible] noncomputable def ec23517_9587_1_100.{u_1} :
    (α : Type) → (R : Type u_1) → (h : CommSemiring.{u_1} R) → (α → R) → (n : Nat) → @MvPolynomial.{0, u_1} (Fin n) R h :=
  fun (α : Type) (R : Type u_1) (h : CommSemiring.{u_1} R) (dec : α → R) (n : Nat) ↦ ec23517_9587_1_94.{u_1} α R h dec n (ec23517_9587_1_81 α)

@[reducible] noncomputable def ec23517_9587_1_101 :
    (α : Type) → List.{0} (ec23517_9587_1_9 α) → ec23517_9587_1_9 α → Prop :=
  fun (α : Type) ↦ @ec23517_9587_1_77 α (List.{0} (ec23517_9587_1_9 α)) (ec23517_9587_1_78 α)

@[reducible] noncomputable def ec23517_9587_1_102 :
    (α : Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → (OAI.NumberTheory.Transcendence.Effective.PolyCode α → Prop) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) ↦ @OAI.NumberTheory.Transcendence.Effective.eFind.{1} (OAI.NumberTheory.Transcendence.Effective.PolyCode α) (ec23517_9587_1_96 α h)

@[reducible] noncomputable def ec23517_9587_1_103 :
    (α : Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → OAI.NumberTheory.Transcendence.Effective.PolyCode α → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{1} (OAI.NumberTheory.Transcendence.Effective.PolyCode α) (ec23517_9587_1_96 α h)

@[reducible] noncomputable def ec23517_9587_1_104 :
    (α : Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → List.{0} (ec23517_9587_1_9 α) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{1} (List.{0} (ec23517_9587_1_9 α)) (ec23517_9587_1_96 α h)

@[reducible] noncomputable def ec23517_9587_1_106 :
    (α : Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) ↦ ec23517_9587_1_103 α h (ec23517_9587_1_81 α)

@[reducible] noncomputable def ec23517_9587_1_107 :
    (α : Type) → OAI.NumberTheory.Transcendence.Effective.PolyCode α → OAI.NumberTheory.Transcendence.Effective.PolyCode α → OAI.NumberTheory.Transcendence.Effective.PolyCode α :=
  fun (α : Type) ↦ @HAppend.hAppend.{0, 0, 0} (OAI.NumberTheory.Transcendence.Effective.PolyCode α) (OAI.NumberTheory.Transcendence.Effective.PolyCode α) (OAI.NumberTheory.Transcendence.Effective.PolyCode α) (@instHAppendOfAppend.{0} (OAI.NumberTheory.Transcendence.Effective.PolyCode α) (ec23517_9587_1_79 α))

@[reducible] noncomputable def ec23517_9587_1_108 :
    (α : Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → (α → ec23517_9587_1_9 α) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{1} (α → ec23517_9587_1_9 α) (@OAI.NumberTheory.Transcendence.Effective.repFun.{1, 0} α (fun (snd : α) ↦ ec23517_9587_1_9 α) h fun (x : α) ↦ ec23517_9587_1_83 α h)

@[reducible] noncomputable def ec23517_9587_1_109.{u_1} :
    (R : Type u_1) → (h : CommSemiring.{u_1} R) → (n : Nat) → Semiring.{u_1} (@AddMonoidAlgebra.{u_1, 0} R (@Finsupp.{0, 0} (Fin n) Nat ec23517_9587_1_5) (ec23517_9587_1_73.{u_1} R h)) :=
  fun (R : Type u_1) (h : CommSemiring.{u_1} R) (n : Nat) ↦ @AddMonoidAlgebra.semiring.{u_1, 0} R (@Finsupp.{0, 0} (Fin n) Nat ec23517_9587_1_5) (ec23517_9587_1_73.{u_1} R h) (@Finsupp.instAddMonoid.{0, 0} (Fin n) Nat Nat.instAddMonoid)

@[reducible] noncomputable def ec23517_9587_1_110.{u_1} :
    (α : Type) → (R : Type u_1) → (h : CommSemiring.{u_1} R) → (α → R) → (n : Nat) → @MvPolynomial.{0, u_1} (Fin n) R h → Prop :=
  fun (α : Type) (R : Type u_1) (h : CommSemiring.{u_1} R) (dec : α → R) (n : Nat) ↦ ec23517_9587_1_89.{u_1} R h n (ec23517_9587_1_100.{u_1} α R h dec n)

@[reducible] noncomputable def ec23517_9587_1_111.{u_1} :
    (R : Type u_1) → (h : CommSemiring.{u_1} R) → (n : Nat) → NonAssocSemiring.{u_1} (@AddMonoidAlgebra.{u_1, 0} R (@Finsupp.{0, 0} (Fin n) Nat ec23517_9587_1_5) (ec23517_9587_1_73.{u_1} R h)) :=
  fun (R : Type u_1) (h : CommSemiring.{u_1} R) (n : Nat) ↦ @AddMonoidAlgebra.nonAssocSemiring.{u_1, 0} R (@Finsupp.{0, 0} (Fin n) Nat ec23517_9587_1_5) (ec23517_9587_1_73.{u_1} R h) (@Finsupp.instAddZeroClass.{0, 0} (Fin n) Nat ec23517_9587_1_8)

@[reducible] noncomputable def ec23517_9587_1_112.{u_1} :
    (α : Type) → (R : Type u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R → (α → R) → (α → Prop) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type) (R : Type u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R) (dec : α → R) (good : α → Prop) ↦ ec23517_9587_1_75.{u_1} R h_1 fun (r : R) ↦ ec23517_9587_1_76 α h fun (z : α) ↦ And (@Eq.{u_1 + 1} R (dec z) r) (good z)

@[reducible] noncomputable def ec23517_9587_1_113 :
    (α : Type) → List.{0} (ec23517_9587_1_9 α) → List.{0} (ec23517_9587_1_9 α) → List.{0} (ec23517_9587_1_9 α) :=
  fun (α : Type) ↦ @HAppend.hAppend.{0, 0, 0} (List.{0} (ec23517_9587_1_9 α)) (List.{0} (ec23517_9587_1_9 α)) (List.{0} (ec23517_9587_1_9 α)) (@instHAppendOfAppend.{0} (List.{0} (ec23517_9587_1_9 α)) (ec23517_9587_1_79 α))

@[reducible] noncomputable def ec23517_9587_1_117.{u_1} :
    (R : Type u_1) → (h : CommSemiring.{u_1} R) → (n : Nat) → FunLike.{u_1 + 1, u_1 + 1, u_1 + 1} (@RingHom.{u_1, u_1} R (@MvPolynomial.{0, u_1} (Fin n) R h) (ec23517_9587_1_88.{u_1} R h) (ec23517_9587_1_111.{u_1} R h n)) R (@MvPolynomial.{0, u_1} (Fin n) R h) :=
  fun (R : Type u_1) (h : CommSemiring.{u_1} R) (n : Nat) ↦ @RingHom.instFunLike.{u_1, u_1} R (@MvPolynomial.{0, u_1} (Fin n) R h) (ec23517_9587_1_88.{u_1} R h) (ec23517_9587_1_111.{u_1} R h n)

@[reducible] noncomputable def ec23517_9587_1_118 :
    (α : Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → (List.{0} (ec23517_9587_1_9 α) → List.{0} (ec23517_9587_1_9 α)) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{1} (List.{0} (ec23517_9587_1_9 α) → List.{0} (ec23517_9587_1_9 α)) (@OAI.NumberTheory.Transcendence.Effective.repFun.{1, 0} (List.{0} (ec23517_9587_1_9 α)) (fun (l : List.{0} (ec23517_9587_1_9 α)) ↦ List.{0} (ec23517_9587_1_9 α)) (ec23517_9587_1_96 α h) fun (x : List.{0} (ec23517_9587_1_9 α)) ↦ ec23517_9587_1_96 α h)

@[reducible] noncomputable def ec23517_9587_1_119.{u_1} :
    (R : Type u_1) → (h : CommSemiring.{u_1} R) → (n : Nat) → @MvPolynomial.{0, u_1} (Fin n) R h → @MvPolynomial.{0, u_1} (Fin n) R h → @MvPolynomial.{0, u_1} (Fin n) R h :=
  fun (R : Type u_1) (h : CommSemiring.{u_1} R) (n : Nat) ↦ @HMul.hMul.{u_1, u_1, u_1} (@MvPolynomial.{0, u_1} (Fin n) R h) (@MvPolynomial.{0, u_1} (Fin n) R h) (@MvPolynomial.{0, u_1} (Fin n) R h) (@instHMul.{u_1} (@MvPolynomial.{0, u_1} (Fin n) R h) (@AddMonoidAlgebra.instMul.{u_1, 0} R (@Finsupp.{0, 0} (Fin n) Nat ec23517_9587_1_5) (ec23517_9587_1_73.{u_1} R h) (@Finsupp.instAdd.{0, 0} (Fin n) Nat ec23517_9587_1_8)))

@[reducible] noncomputable def ec23517_9587_1_120.{u_1} :
    (R : Type u_1) → (h : CommSemiring.{u_1} R) → (n : Nat) → @MvPolynomial.{0, u_1} (Fin n) R h :=
  fun (R : Type u_1) (h : CommSemiring.{u_1} R) (n : Nat) ↦ @OfNat.ofNat.{u_1} (@MvPolynomial.{0, u_1} (Fin n) R h) (nat_lit 0) (@Zero.toOfNat0.{u_1} (@MvPolynomial.{0, u_1} (Fin n) R h) (@MulZeroClass.toZero.{u_1} (@MvPolynomial.{0, u_1} (Fin n) R h) (@instMulZeroClassOfSemiring.{u_1} (@MvPolynomial.{0, u_1} (Fin n) R h) (ec23517_9587_1_109.{u_1} R h n))))

@[reducible] noncomputable def ec23517_9587_1_121.{u_1} :
    (R : Type u_1) → (h : CommSemiring.{u_1} R) → (n : Nat) → @MvPolynomial.{0, u_1} (Fin n) R h → Prop :=
  fun (R : Type u_1) (h : CommSemiring.{u_1} R) (n : Nat) ↦ ec23517_9587_1_89.{u_1} R h n (ec23517_9587_1_120.{u_1} R h n)

@[reducible] noncomputable def ec23517_9587_1_122.{u_1} :
    (R : Type u_1) → (h : CommSemiring.{u_1} R) → (n : Nat) → @MvPolynomial.{0, u_1} (Fin n) R h → @MvPolynomial.{0, u_1} (Fin n) R h → @MvPolynomial.{0, u_1} (Fin n) R h :=
  fun (R : Type u_1) (h : CommSemiring.{u_1} R) (n : Nat) ↦ @HAdd.hAdd.{u_1, u_1, u_1} (@MvPolynomial.{0, u_1} (Fin n) R h) (@MvPolynomial.{0, u_1} (Fin n) R h) (@MvPolynomial.{0, u_1} (Fin n) R h) (@instHAdd.{u_1} (@MvPolynomial.{0, u_1} (Fin n) R h) (@Distrib.toAdd.{u_1} (@MvPolynomial.{0, u_1} (Fin n) R h) (@instDistribOfSemiring.{u_1} (@MvPolynomial.{0, u_1} (Fin n) R h) (ec23517_9587_1_109.{u_1} R h n))))

@[reducible] noncomputable def ec23517_9587_1_123.{u_1} :
    (α : Type) → (R : Type u_1) → CommSemiring.{u_1} R → (α → R) → Nat → Prop → Prop :=
  fun (α : Type) (R : Type u_1) (h : CommSemiring.{u_1} R) (dec : α → R) (n : Nat) ↦ And (ec23517_9587_1_110.{u_1} α R h dec n (ec23517_9587_1_120.{u_1} R h n))

@[reducible] noncomputable def ec23517_9587_1_124.{u_1} :
    (α : Type) → (R : Type u_1) → (h : CommSemiring.{u_1} R) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → (α → R) → (α → Prop) → (n : Nat) → @MvPolynomial.{0, u_1} (Fin n) R h → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type) (R : Type u_1) (h : CommSemiring.{u_1} R) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) (dec : α → R) (good : α → Prop) (n : Nat) (p : @MvPolynomial.{0, u_1} (Fin n) R h) ↦ ec23517_9587_1_102 α h_1 fun (l : OAI.NumberTheory.Transcendence.Effective.PolyCode α) ↦ And (ec23517_9587_1_89.{u_1} R h n (ec23517_9587_1_94.{u_1} α R h dec n l) p) (∀ (t : ec23517_9587_1_9 α), ec23517_9587_1_99 α l t → And (good (@ec23517_9587_1_4 α t)) (∀ (i : Nat), ec23517_9587_1_13 (@ec23517_9587_1_1 α t) i → ec23517_9587_1_6 i n))

@[reducible] noncomputable def ec23517_9587_1_125.{u_1} :
    (R : Type u_1) → (h : CommSemiring.{u_1} R) → (n : Nat) → (a : R) → ec23517_9587_1_91.{u_1} R h n a :=
  fun (R : Type u_1) (h : CommSemiring.{u_1} R) (n : Nat) ↦ @DFunLike.coe.{max 1 (u_1 + 1), u_1 + 1, max 1 (u_1 + 1)} (@RingHom.{u_1, u_1} R (@MvPolynomial.{0, u_1} (Fin n) R h) (ec23517_9587_1_88.{u_1} R h) (ec23517_9587_1_111.{u_1} R h n)) R (ec23517_9587_1_91.{u_1} R h n) (ec23517_9587_1_117.{u_1} R h n) (ec23517_9587_1_86.{u_1} R h n)

@[reducible] noncomputable def ec23517_9587_1_126.{u_1} :
    (R : Type u_1) → (h : CommSemiring.{u_1} R) → (n : Nat) → (a : R) → ec23517_9587_1_91.{u_1} R h n a :=
  fun (R : Type u_1) (h : CommSemiring.{u_1} R) (n : Nat) ↦ @DFunLike.coe.{u_1 + 1, u_1 + 1, u_1 + 1} (@RingHom.{u_1, u_1} R (@MvPolynomial.{0, u_1} (Fin n) R h) (ec23517_9587_1_88.{u_1} R h) (ec23517_9587_1_111.{u_1} R h n)) R (ec23517_9587_1_91.{u_1} R h n) (ec23517_9587_1_117.{u_1} R h n) (ec23517_9587_1_86.{u_1} R h n)

@[reducible] noncomputable def ec23517_9587_1_129.{u_1} :
    (α : Type) → (R : Type u_1) → CommSemiring.{u_1} R → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → (α → R) → (α → Prop) → Nat → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type) (R : Type u_1) (h : CommSemiring.{u_1} R) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) (dec : α → R) (good : α → Prop) (n : Nat) ↦ ec23517_9587_1_102 α h_1 fun (l : OAI.NumberTheory.Transcendence.Effective.PolyCode α) ↦ And (ec23517_9587_1_89.{u_1} R h n (ec23517_9587_1_94.{u_1} α R h dec n l) (ec23517_9587_1_120.{u_1} R h n)) (∀ (t : ec23517_9587_1_9 α), ec23517_9587_1_99 α l t → And (good (@ec23517_9587_1_4 α t)) (∀ (i : Nat), ec23517_9587_1_13 (@ec23517_9587_1_1 α t) i → ec23517_9587_1_6 i n))

@[reducible] noncomputable def ec23517_9587_1_130.{u_1} :
    (α : Type) → (R : Type u_1) → CommSemiring.{u_1} R → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R → (α → R) → (α → Prop) → Nat → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type) (R : Type u_1) (h : CommSemiring.{u_1} R) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) (h_2 : OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R) (dec : α → R) (good : α → Prop) (n : Nat) ↦ ec23517_9587_1_75.{u_1} R h_2 fun (r : R) ↦ ec23517_9587_1_102 α h_1 fun (l : OAI.NumberTheory.Transcendence.Effective.PolyCode α) ↦ And (ec23517_9587_1_89.{u_1} R h n (ec23517_9587_1_94.{u_1} α R h dec n l) (ec23517_9587_1_125.{u_1} R h n r)) (∀ (t : ec23517_9587_1_9 α), ec23517_9587_1_99 α l t → And (good (@ec23517_9587_1_4 α t)) (∀ (i : Nat), ec23517_9587_1_13 (@ec23517_9587_1_1 α t) i → ec23517_9587_1_6 i n))

@[reducible] noncomputable def ec23517_9587_1_135 :
    (α : Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → ec23517_9587_1_9 α → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) ↦ ec23517_9587_1_95 α h

@[reducible] noncomputable def ec23517_9587_1_136 :
    (α : Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → (OAI.NumberTheory.Transcendence.Effective.PolyCode α → Prop) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) ↦ ec23517_9587_1_102 α h

@[reducible] noncomputable def ec23517_9587_1_137 :
    (α : Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (Prod.{0, 0} (List.{0} Nat) α) :=
  fun (α : Type) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) ↦ ec23517_9587_1_83 α h

@[reducible] noncomputable def ec23517_9587_1_138 :
    (α : Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → OAI.NumberTheory.Transcendence.Effective.PolyCode α → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) ↦ ec23517_9587_1_103 α h

@[reducible] noncomputable def ec23517_9587_1_139 :
    (α : Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → α → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) ↦ ec23517_9587_1_72 α h

@[reducible] noncomputable def ec23517_9587_1_140 :
    (α : Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → List.{0} (ec23517_9587_1_9 α) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) ↦ ec23517_9587_1_104 α h

@[reducible] noncomputable def ec23517_9587_1_141 :
    (α : Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → (List.{0} (ec23517_9587_1_9 α) → List.{0} (ec23517_9587_1_9 α)) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) ↦ ec23517_9587_1_118 α h

@[reducible] noncomputable def ec23517_9587_1_142.{u_1} :
    (R : Type u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R → R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R) ↦ ec23517_9587_1_70.{u_1} R h

@[reducible] noncomputable def ec23517_9587_1_143 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token

@[reducible] noncomputable def ec23517_9587_1_144 :
    (α : Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) ↦ ec23517_9587_1_106 α h

@[reducible] noncomputable def ec23517_9587_1_145 :
    (α : Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → (α → ec23517_9587_1_9 α) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) ↦ ec23517_9587_1_108 α h

@[reducible] noncomputable def ec23517_9587_1_149.{u_1} :
    (R : Type u_1) → (h : CommSemiring.{u_1} R) → (n : Nat) → @MvPolynomial.{0, u_1} (Fin n) R h :=
  fun (R : Type u_1) (h : CommSemiring.{u_1} R) (n : Nat) ↦ ec23517_9587_1_120.{u_1} R h n

@[reducible] noncomputable def ec23517_9587_1_150.{u_1} :
    (R : Type u_1) → (h : CommSemiring.{u_1} R) → (n : Nat) → @MvPolynomial.{0, u_1} (Fin n) R h → @MvPolynomial.{0, u_1} (Fin n) R h → @MvPolynomial.{0, u_1} (Fin n) R h :=
  fun (R : Type u_1) (h : CommSemiring.{u_1} R) (n : Nat) ↦ ec23517_9587_1_119.{u_1} R h n

@[reducible] noncomputable def ec23517_9587_1_151.{u_1} :
    (R : Type u_1) → (h : CommSemiring.{u_1} R) → (n : Nat) → Fin n → @MvPolynomial.{0, u_1} (Fin n) R h :=
  fun (R : Type u_1) (h : CommSemiring.{u_1} R) (n : Nat) ↦ ec23517_9587_1_87.{u_1} R h n

@[reducible] noncomputable def ec23517_9587_1_155.{u_1} :
    (R : Type u_1) → (h : CommSemiring.{u_1} R) → (n : Nat) → @MvPolynomial.{0, u_1} (Fin n) R h → @MvPolynomial.{0, u_1} (Fin n) R h → @MvPolynomial.{0, u_1} (Fin n) R h :=
  fun (R : Type u_1) (h : CommSemiring.{u_1} R) (n : Nat) ↦ ec23517_9587_1_122.{u_1} R h n

@[reducible] noncomputable def ec23517_9587_1_156.{u_1} :
    (R : Type u_1) → (h : CommSemiring.{u_1} R) → (n : Nat) → @MvPolynomial.{0, u_1} (Fin n) R h → Prop :=
  fun (R : Type u_1) (h : CommSemiring.{u_1} R) (n : Nat) ↦ ec23517_9587_1_121.{u_1} R h n

@[reducible] noncomputable def ec23517_9587_1_157.{u_1} :
    (R : Type u_1) → (h : CommSemiring.{u_1} R) → (n : Nat) → (a : R) → ec23517_9587_1_91.{u_1} R h n a :=
  fun (R : Type u_1) (h : CommSemiring.{u_1} R) (n : Nat) ↦ ec23517_9587_1_125.{u_1} R h n

@[reducible] noncomputable def ec23517_9587_1_159.{u_1} :
    (R : Type u_1) → (h : CommSemiring.{u_1} R) → (n : Nat) → (a : R) → ec23517_9587_1_91.{u_1} R h n a :=
  fun (R : Type u_1) (h : CommSemiring.{u_1} R) (n : Nat) ↦ ec23517_9587_1_126.{u_1} R h n

@[reducible] noncomputable def ec23517_9587_1_161.{u_1} :
    (R : Type u_1) → (h : CommSemiring.{u_1} R) → (n : Nat) → @MvPolynomial.{0, u_1} (Fin n) R h → @MvPolynomial.{0, u_1} (Fin n) R h → Prop :=
  fun (R : Type u_1) (h : CommSemiring.{u_1} R) (n : Nat) ↦ ec23517_9587_1_89.{u_1} R h n

@[reducible] noncomputable def ec23517_9587_1_162 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ OAI.NumberTheory.Transcendence.Effective.envMore (ec23517_9587_1_143 token)

@[reducible] noncomputable def ec23517_9587_1_167.{u_1} :
    (α : Type) → (R : Type u_1) → (h : CommSemiring.{u_1} R) → (α → R) → (n : Nat) → OAI.NumberTheory.Transcendence.Effective.PolyCode α → @MvPolynomial.{0, u_1} (Fin n) R h :=
  fun (α : Type) (R : Type u_1) (h : CommSemiring.{u_1} R) (dec : α → R) (n : Nat) ↦ ec23517_9587_1_94.{u_1} α R h dec n

@[reducible] noncomputable def ec23517_9587_1_168.{u_1} :
    (α : Type) → (R : Type u_1) → (h : CommSemiring.{u_1} R) → (α → R) → (n : Nat) → @MvPolynomial.{0, u_1} (Fin n) R h → Prop :=
  fun (α : Type) (R : Type u_1) (h : CommSemiring.{u_1} R) (dec : α → R) (n : Nat) ↦ ec23517_9587_1_110.{u_1} α R h dec n

@[reducible] noncomputable def ec23517_9587_1_169.{u_1} :
    (α : Type) → (R : Type u_1) → CommSemiring.{u_1} R → (α → R) → Nat → Prop → Prop :=
  fun (α : Type) (R : Type u_1) (h : CommSemiring.{u_1} R) (dec : α → R) (n : Nat) ↦ ec23517_9587_1_123.{u_1} α R h dec n

@[reducible] noncomputable def ec23517_9587_1_170.{u_1} :
    (α : Type) → (R : Type u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R → (α → R) → (α → Prop) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type) (R : Type u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R) (dec : α → R) (good : α → Prop) ↦ ec23517_9587_1_112.{u_1} α R h h_1 dec good

@[reducible] noncomputable def ec23517_9587_1_171.{u_1} :
    (α : Type) → (R : Type u_1) → CommSemiring.{u_1} R → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → (α → R) → (α → Prop) → Nat → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type) (R : Type u_1) (h : CommSemiring.{u_1} R) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) (dec : α → R) (good : α → Prop) (n : Nat) ↦ ec23517_9587_1_129.{u_1} α R h h_1 dec good n

@[reducible] noncomputable def ec23517_9587_1_175.{u_1} :
    (α : Type) → (R : Type u_1) → CommSemiring.{u_1} R → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R → (α → R) → (α → Prop) → Nat → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type) (R : Type u_1) (h : CommSemiring.{u_1} R) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) (h_2 : OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R) (dec : α → R) (good : α → Prop) (n : Nat) ↦ ec23517_9587_1_130.{u_1} α R h h_1 h_2 dec good n

@[reducible] noncomputable def ec23517_9587_1_177 :
    (α : Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → α → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) ↦ ec23517_9587_1_139 α h

@[reducible] noncomputable def ec23517_9587_1_178 :
    (α : Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → OAI.NumberTheory.Transcendence.Effective.PolyCode α → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) ↦ ec23517_9587_1_138 α h

@[reducible] noncomputable def ec23517_9587_1_179 :
    (α : Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (Prod.{0, 0} (List.{0} Nat) α) :=
  fun (α : Type) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) ↦ ec23517_9587_1_137 α h

@[reducible] noncomputable def ec23517_9587_1_180 :
    (α : Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → List.{0} (ec23517_9587_1_9 α) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) ↦ ec23517_9587_1_140 α h

@[reducible] noncomputable def ec23517_9587_1_181.{u_1} :
    (R : Type u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R → R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R) (r : R) ↦ ec23517_9587_1_142.{u_1} R h r

@[reducible] noncomputable def ec23517_9587_1_182.{u_1} :
    (R : Type u_1) → (h : CommSemiring.{u_1} R) → (n : Nat) → (a : R) → ec23517_9587_1_91.{u_1} R h n a :=
  fun (R : Type u_1) (h : CommSemiring.{u_1} R) (n : Nat) ↦ ec23517_9587_1_159.{u_1} R h n

@[reducible] noncomputable def ec23517_9587_1_183.{u_1} :
    (R : Type u_1) → (h : CommSemiring.{u_1} R) → (n : Nat) → @MvPolynomial.{0, u_1} (Fin n) R h → @MvPolynomial.{0, u_1} (Fin n) R h → Prop :=
  fun (R : Type u_1) (h : CommSemiring.{u_1} R) (n : Nat) ↦ ec23517_9587_1_161.{u_1} R h n

@[reducible] noncomputable def ec23517_9587_1_184.{u_1} :
    (R : Type u_1) → (h : CommSemiring.{u_1} R) → (n : Nat) → (r : R) → ec23517_9587_1_91.{u_1} R h n r :=
  fun (R : Type u_1) (h : CommSemiring.{u_1} R) (n : Nat) (r : R) ↦ ec23517_9587_1_157.{u_1} R h n r

@[reducible] noncomputable def ec23517_9587_1_185.{u_1} :
    (R : Type u_1) → (h : CommSemiring.{u_1} R) → (n : Nat) → (r : R) → ec23517_9587_1_91.{u_1} R h n r :=
  fun (R : Type u_1) (h : CommSemiring.{u_1} R) (n : Nat) (r : R) ↦ ec23517_9587_1_182.{u_1} R h n r

@[reducible] noncomputable def ec23517_9587_1_186.{u_1} :
    (α : Type) → (R : Type u_1) → (h : CommSemiring.{u_1} R) → (α → R) → (n : Nat) → OAI.NumberTheory.Transcendence.Effective.PolyCode α → @MvPolynomial.{0, u_1} (Fin n) R h :=
  fun (α : Type) (R : Type u_1) (h : CommSemiring.{u_1} R) (dec : α → R) (n : Nat) ↦ ec23517_9587_1_167.{u_1} α R h dec n

@[reducible] noncomputable def ec23517_9587_1_187.{u_1} :
    (α : Type) → (R : Type u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R → (α → R) → (α → Prop) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type) (R : Type u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R) (dec : α → R) (good : α → Prop) ↦ ec23517_9587_1_170.{u_1} α R h h_1 dec good

@[reducible] noncomputable def ec23517_9587_1_188.{u_1} :
    (R : Type u_1) → (h : CommSemiring.{u_1} R) → (n : Nat) → R → @MvPolynomial.{0, u_1} (Fin n) R h → Prop :=
  fun (R : Type u_1) (h : CommSemiring.{u_1} R) (n : Nat) (r : R) ↦ ec23517_9587_1_183.{u_1} R h n (ec23517_9587_1_185.{u_1} R h n r)

@[reducible] noncomputable def ec23517_9587_1_189.{u_1} :
    (α : Type) → (R : Type u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → (α → R) → (α → Prop) → R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type) (R : Type u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) (dec : α → R) (good : α → Prop) (r : R) ↦ ec23517_9587_1_76 α h fun (z : α) ↦ And (@Eq.{u_1 + 1} R (dec z) r) (good z)

@[reducible] noncomputable def ec23517_9587_1_190.{u_1} :
    (α : Type) → (R : Type u_1) → CommSemiring.{u_1} R → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → (α → R) → (α → Prop) → Nat → R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type) (R : Type u_1) (h : CommSemiring.{u_1} R) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) (dec : α → R) (good : α → Prop) (n : Nat) (r : R) ↦ ec23517_9587_1_136 α h_1 fun (l : OAI.NumberTheory.Transcendence.Effective.PolyCode α) ↦ And (ec23517_9587_1_183.{u_1} R h n (ec23517_9587_1_186.{u_1} α R h dec n l) (ec23517_9587_1_184.{u_1} R h n r)) (∀ (t : ec23517_9587_1_9 α), ec23517_9587_1_99 α l t → And (good (@ec23517_9587_1_4 α t)) (∀ (i : Nat), ec23517_9587_1_13 (@ec23517_9587_1_1 α t) i → ec23517_9587_1_6 i n))

@[reducible] noncomputable def ec23517_9587_1_191 :
    (α : Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → OAI.NumberTheory.Transcendence.Effective.PolyCode α → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) ↦ ec23517_9587_1_178 α h

@[reducible] noncomputable def ec23517_9587_1_192 :
    (α : Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → List.{0} (ec23517_9587_1_9 α) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) ↦ ec23517_9587_1_180 α h

@[reducible] noncomputable def ec23517_9587_1_193 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec23517_9587_1_162 token token_1

@[reducible] noncomputable def ec23517_9587_1_194 :
    (α : Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → α → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) ↦ ec23517_9587_1_177 α h

@[reducible] noncomputable def ec23517_9587_1_195 :
    (α : Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (Prod.{0, 0} (List.{0} Nat) α) :=
  fun (α : Type) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) ↦ ec23517_9587_1_179 α h

@[reducible] noncomputable def ec23517_9587_1_196.{u_1} :
    (R : Type u_1) → (h : CommSemiring.{u_1} R) → (n : Nat) → @MvPolynomial.{0, u_1} (Fin n) R h → @MvPolynomial.{0, u_1} (Fin n) R h → Prop :=
  fun (R : Type u_1) (h : CommSemiring.{u_1} R) (n : Nat) ↦ ec23517_9587_1_183.{u_1} R h n

@[reducible] noncomputable def ec23517_9587_1_197 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EProg → OAI.NumberTheory.Transcendence.Effective.ETask → Prop :=
  fun (token token_1 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ OAI.NumberTheory.Transcendence.Effective.Runs (ec23517_9587_1_193 token token_1)

@[reducible] noncomputable def ec23517_9587_1_201.{u_1} :
    (R : Type u_1) → (h : CommSemiring.{u_1} R) → (n : Nat) → (a : R) → ec23517_9587_1_91.{u_1} R h n a :=
  fun (R : Type u_1) (h : CommSemiring.{u_1} R) (n : Nat) ↦ ec23517_9587_1_182.{u_1} R h n

@[reducible] noncomputable def ec23517_9587_1_203.{u_1} :
    (R : Type u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R → R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R) (r : R) ↦ ec23517_9587_1_181.{u_1} R h r

@[reducible] noncomputable def ec23517_9587_1_204.{u_1} :
    (R : Type u_1) → (h : CommSemiring.{u_1} R) → (n : Nat) → (r : R) → ec23517_9587_1_91.{u_1} R h n r :=
  fun (R : Type u_1) (h : CommSemiring.{u_1} R) (n : Nat) (r : R) ↦ ec23517_9587_1_185.{u_1} R h n r

@[reducible] noncomputable def ec23517_9587_1_205.{u_1} :
    (R : Type u_1) → (h : CommSemiring.{u_1} R) → (n : Nat) → R → @MvPolynomial.{0, u_1} (Fin n) R h → Prop :=
  fun (R : Type u_1) (h : CommSemiring.{u_1} R) (n : Nat) (r : R) ↦ ec23517_9587_1_188.{u_1} R h n r

@[reducible] noncomputable def ec23517_9587_1_207.{u_1} :
    (R : Type u_1) → (h : CommSemiring.{u_1} R) → (n : Nat) → (r : R) → ec23517_9587_1_91.{u_1} R h n r :=
  fun (R : Type u_1) (h : CommSemiring.{u_1} R) (n : Nat) (r : R) ↦ ec23517_9587_1_184.{u_1} R h n r

@[reducible] noncomputable def ec23517_9587_1_209.{u_1} :
    (α : Type) → (R : Type u_1) → (h : CommSemiring.{u_1} R) → (α → R) → (n : Nat) → OAI.NumberTheory.Transcendence.Effective.PolyCode α → @MvPolynomial.{0, u_1} (Fin n) R h :=
  fun (α : Type) (R : Type u_1) (h : CommSemiring.{u_1} R) (dec : α → R) (n : Nat) ↦ ec23517_9587_1_186.{u_1} α R h dec n

@[reducible] noncomputable def ec23517_9587_1_210.{u_1} :
    (α : Type) → (R : Type u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R → (α → R) → (α → Prop) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type) (R : Type u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R) (dec : α → R) (good : α → Prop) ↦ ec23517_9587_1_187.{u_1} α R h h_1 dec good

@[reducible] noncomputable def ec23517_9587_1_211.{u_1} :
    (α : Type) → (R : Type u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → (α → R) → (α → Prop) → R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type) (R : Type u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) (dec : α → R) (good : α → Prop) (r : R) ↦ ec23517_9587_1_189.{u_1} α R h dec good r

@[reducible] noncomputable def ec23517_9587_1_212.{u_1} :
    (α : Type) → (R : Type u_1) → CommSemiring.{u_1} R → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → (α → R) → (α → Prop) → Nat → R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type) (R : Type u_1) (h : CommSemiring.{u_1} R) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) (dec : α → R) (good : α → Prop) (n : Nat) (r : R) ↦ ec23517_9587_1_190.{u_1} α R h h_1 dec good n r

@[reducible] noncomputable def ec23517_9587_1_214 :
    (α : Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → OAI.NumberTheory.Transcendence.Effective.PolyCode α → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) ↦ ec23517_9587_1_191 α h

@[reducible] noncomputable def ec23517_9587_1_216 :
    (α : Type) → α → Prod.{0, 0} (List.{0} Nat) α :=
  fun (α : Type) (z : α) ↦ ec23517_9587_1_82 α z

@[reducible] noncomputable def ec23517_9587_1_217 :
    (α : Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → List.{0} (ec23517_9587_1_9 α) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) ↦ ec23517_9587_1_192 α h

@[reducible] noncomputable def ec23517_9587_1_218 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EProg → OAI.NumberTheory.Transcendence.Effective.ETask → Prop :=
  fun (token token_1 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec23517_9587_1_197 token token_1

@[reducible] noncomputable def ec23517_9587_1_220 :
    (α : Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (Prod.{0, 0} (List.{0} Nat) α) :=
  fun (α : Type) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) ↦ ec23517_9587_1_195 α h

@[reducible] noncomputable def ec23517_9587_1_221 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec23517_9587_1_193 token token_1

@[reducible] noncomputable def ec23517_9587_1_223 :
    (α : Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → α → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) (z : α) ↦ ec23517_9587_1_194 α h z

@[reducible] noncomputable def ec23517_9587_1_224.{u_1} :
    (R : Type u_1) → (h : CommSemiring.{u_1} R) → (n : Nat) → @MvPolynomial.{0, u_1} (Fin n) R h → @MvPolynomial.{0, u_1} (Fin n) R h → Prop :=
  fun (R : Type u_1) (h : CommSemiring.{u_1} R) (n : Nat) ↦ ec23517_9587_1_196.{u_1} R h n

@[reducible] noncomputable def ec23517_9587_1_225.{u_1} :
    (R : Type u_1) → (h : CommSemiring.{u_1} R) → (n : Nat) → (a : R) → ec23517_9587_1_91.{u_1} R h n a :=
  fun (R : Type u_1) (h : CommSemiring.{u_1} R) (n : Nat) ↦ ec23517_9587_1_201.{u_1} R h n

@[reducible] noncomputable def ec23517_9587_1_226.{u_1} :
    (R : Type u_1) → (h : CommSemiring.{u_1} R) → (n : Nat) → R → @MvPolynomial.{0, u_1} (Fin n) R h → Prop :=
  fun (R : Type u_1) (h : CommSemiring.{u_1} R) (n : Nat) (r : R) ↦ ec23517_9587_1_205.{u_1} R h n r

@[reducible] noncomputable def ec23517_9587_1_227.{u_1} :
    (R : Type u_1) → (h : CommSemiring.{u_1} R) → (n : Nat) → (r : R) → ec23517_9587_1_91.{u_1} R h n r :=
  fun (R : Type u_1) (h : CommSemiring.{u_1} R) (n : Nat) (r : R) ↦ ec23517_9587_1_204.{u_1} R h n r

@[reducible] noncomputable def ec23517_9587_1_228.{u_1} :
    (R : Type u_1) → (h : CommSemiring.{u_1} R) → (n : Nat) → (r : R) → ec23517_9587_1_91.{u_1} R h n r :=
  fun (R : Type u_1) (h : CommSemiring.{u_1} R) (n : Nat) (r : R) ↦ ec23517_9587_1_207.{u_1} R h n r

@[reducible] noncomputable def ec23517_9587_1_229 :
    (α : Type) → α → List.{0} (ec23517_9587_1_9 α) → List.{0} (ec23517_9587_1_9 α) :=
  fun (α : Type) (z : α) ↦ ec23517_9587_1_71 α (ec23517_9587_1_216 α z)

@[reducible] noncomputable def ec23517_9587_1_230.{u_1} :
    (α : Type) → (R : Type u_1) → (h : CommSemiring.{u_1} R) → (α → R) → (n : Nat) → OAI.NumberTheory.Transcendence.Effective.PolyCode α → @MvPolynomial.{0, u_1} (Fin n) R h :=
  fun (α : Type) (R : Type u_1) (h : CommSemiring.{u_1} R) (dec : α → R) (n : Nat) ↦ ec23517_9587_1_209.{u_1} α R h dec n

@[reducible] noncomputable def ec23517_9587_1_231 :
    (α : Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → α → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) (z : α) ↦ ec23517_9587_1_135 α h (ec23517_9587_1_216 α z)

@[reducible] noncomputable def ec23517_9587_1_232 :
    (α : Type) → α → List.{0} (ec23517_9587_1_9 α) :=
  fun (α : Type) (z : α) ↦ ec23517_9587_1_229 α z (ec23517_9587_1_81 α)

@[reducible] noncomputable def ec23517_9587_1_233 :
    (α : Type) → (α → Prop) → α → Prop → Prop :=
  fun (α : Type) (good : α → Prop) (z : α) ↦ And (good (@ec23517_9587_1_4 α (ec23517_9587_1_216 α z)))

@[reducible] noncomputable def ec23517_9587_1_234.{u_1} :
    (α : Type) → (R : Type u_1) → CommSemiring.{u_1} R → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → (α → R) → (α → Prop) → Nat → R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type) (R : Type u_1) (h : CommSemiring.{u_1} R) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) (dec : α → R) (good : α → Prop) (n : Nat) (r : R) ↦ ec23517_9587_1_212.{u_1} α R h h_1 dec good n r

@[reducible] noncomputable def ec23517_9587_1_235 :
    (α : Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → α → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) (z : α) ↦ ec23517_9587_1_214 α h (ec23517_9587_1_232 α z)

@[reducible] noncomputable def ec23517_9587_1_236.{u_1} :
    (α : Type) → (R : Type u_1) → (h : CommSemiring.{u_1} R) → (α → R) → (n : Nat) → α → @MvPolynomial.{0, u_1} (Fin n) R h :=
  fun (α : Type) (R : Type u_1) (h : CommSemiring.{u_1} R) (dec : α → R) (n : Nat) (z : α) ↦ ec23517_9587_1_230.{u_1} α R h dec n (ec23517_9587_1_232 α z)

@[reducible] noncomputable def ec23517_9587_1_237.{u_1} :
    (α : Type) → (R : Type u_1) → (h : CommSemiring.{u_1} R) → (α → R) → (n : Nat) → α → @MvPolynomial.{0, u_1} (Fin n) R h → Prop :=
  fun (α : Type) (R : Type u_1) (h : CommSemiring.{u_1} R) (dec : α → R) (n : Nat) (z : α) ↦ ec23517_9587_1_224.{u_1} R h n (ec23517_9587_1_236.{u_1} α R h dec n z)

@[reducible] noncomputable def ec23517_9587_1_238.{u_1} :
    (α : Type) → (R : Type u_1) → CommSemiring.{u_1} R → (α → R) → Nat → R → α → Prop → Prop :=
  fun (α : Type) (R : Type u_1) (h : CommSemiring.{u_1} R) (dec : α → R) (n : Nat) (r : R) (z : α) ↦ And (ec23517_9587_1_237.{u_1} α R h dec n z (ec23517_9587_1_228.{u_1} R h n r))

@[reducible] noncomputable def ec23517_9587_1_240 :
    (α : Type) → α → Prod.{0, 0} (List.{0} Nat) α :=
  fun (α : Type) (z : α) ↦ ec23517_9587_1_216 α z

@[reducible] noncomputable def ec23517_9587_1_241 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec23517_9587_1_221 token token_1

@[reducible] noncomputable def ec23517_9587_1_245 :
    (α : Type) → α → List.{0} (ec23517_9587_1_9 α) :=
  fun (α : Type) (z : α) ↦ ec23517_9587_1_232 α z

@[reducible] noncomputable def ec23517_9587_1_246 :
    (α : Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → List.{0} (ec23517_9587_1_9 α) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) ↦ ec23517_9587_1_217 α h

@[reducible] noncomputable def ec23517_9587_1_247 :
    (α : Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (Prod.{0, 0} (List.{0} Nat) α) :=
  fun (α : Type) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) ↦ ec23517_9587_1_220 α h

@[reducible] noncomputable def ec23517_9587_1_248 :
    (α : Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → α → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) (z : α) ↦ ec23517_9587_1_231 α h z

@[reducible] noncomputable def ec23517_9587_1_249.{u_1} :
    (R : Type u_1) → (h : CommSemiring.{u_1} R) → (n : Nat) → @MvPolynomial.{0, u_1} (Fin n) R h → @MvPolynomial.{0, u_1} (Fin n) R h → Prop :=
  fun (R : Type u_1) (h : CommSemiring.{u_1} R) (n : Nat) ↦ ec23517_9587_1_224.{u_1} R h n

@[reducible] noncomputable def ec23517_9587_1_250 :
    (α : Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → α → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) (z : α) ↦ ec23517_9587_1_223 α h z

@[reducible] noncomputable def ec23517_9587_1_251.{u_1} :
    (R : Type u_1) → (h : CommSemiring.{u_1} R) → (n : Nat) → (a : R) → ec23517_9587_1_91.{u_1} R h n a :=
  fun (R : Type u_1) (h : CommSemiring.{u_1} R) (n : Nat) ↦ ec23517_9587_1_225.{u_1} R h n

@[reducible] noncomputable def ec23517_9587_1_252 :
    (α : Type) → (α → Prop) → α → Prop → Prop :=
  fun (α : Type) (good : α → Prop) (z : α) ↦ ec23517_9587_1_233 α good z

@[reducible] noncomputable def ec23517_9587_1_253 :
    (α : Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → α → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) (z : α) ↦ ec23517_9587_1_235 α h z

@[reducible] noncomputable def ec23517_9587_1_254.{u_1} :
    (R : Type u_1) → (h : CommSemiring.{u_1} R) → (n : Nat) → R → @MvPolynomial.{0, u_1} (Fin n) R h → Prop :=
  fun (R : Type u_1) (h : CommSemiring.{u_1} R) (n : Nat) (r : R) ↦ ec23517_9587_1_226.{u_1} R h n r

@[reducible] noncomputable def ec23517_9587_1_255.{u_1} :
    (R : Type u_1) → (h : CommSemiring.{u_1} R) → (n : Nat) → (r : R) → ec23517_9587_1_91.{u_1} R h n r :=
  fun (R : Type u_1) (h : CommSemiring.{u_1} R) (n : Nat) (r : R) ↦ ec23517_9587_1_227.{u_1} R h n r

@[reducible] noncomputable def ec23517_9587_1_257.{u_1} :
    (R : Type u_1) → (h : CommSemiring.{u_1} R) → (n : Nat) → (r : R) → ec23517_9587_1_91.{u_1} R h n r :=
  fun (R : Type u_1) (h : CommSemiring.{u_1} R) (n : Nat) (r : R) ↦ ec23517_9587_1_228.{u_1} R h n r

@[reducible] noncomputable def ec23517_9587_1_258.{u_1} :
    (α : Type) → (R : Type u_1) → (h : CommSemiring.{u_1} R) → (α → R) → (n : Nat) → α → @MvPolynomial.{0, u_1} (Fin n) R h → Prop :=
  fun (α : Type) (R : Type u_1) (h : CommSemiring.{u_1} R) (dec : α → R) (n : Nat) (z : α) ↦ ec23517_9587_1_237.{u_1} α R h dec n z

@[reducible] noncomputable def ec23517_9587_1_259.{u_1} :
    (α : Type) → (R : Type u_1) → (h : CommSemiring.{u_1} R) → (α → R) → (n : Nat) → α → @MvPolynomial.{0, u_1} (Fin n) R h :=
  fun (α : Type) (R : Type u_1) (h : CommSemiring.{u_1} R) (dec : α → R) (n : Nat) (z : α) ↦ ec23517_9587_1_236.{u_1} α R h dec n z

@[reducible] noncomputable def ec23517_9587_1_260.{u_1} :
    (α : Type) → (R : Type u_1) → CommSemiring.{u_1} R → (α → R) → Nat → R → α → Prop → Prop :=
  fun (α : Type) (R : Type u_1) (h : CommSemiring.{u_1} R) (dec : α → R) (n : Nat) (r : R) (z : α) ↦ ec23517_9587_1_238.{u_1} α R h dec n r z

@[reducible] noncomputable def ec23517_9587_1_261 :
    (α : Type) → α → Prod.{0, 0} (List.{0} Nat) α :=
  fun (α : Type) (z : α) ↦ ec23517_9587_1_240 α z

@[reducible] noncomputable def ec23517_9587_1_262 :
    (α : Type) → α → ec23517_9587_1_9 α → Prop → Prop :=
  fun (α : Type) (z : α) (t : ec23517_9587_1_9 α) ↦ Or (ec23517_9587_1_74 α t (ec23517_9587_1_261 α z))

@[reducible] noncomputable def ec23517_9587_1_263 :
    (α : Type) → List.{0} α → α → Prop :=
  fun (α : Type) ↦ @Membership.mem.{0, 0} α (List.{0} α) (@List.instMembership.{0} α)

@[reducible] noncomputable def ec23517_9587_1_264 :
    (α : Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → (OAI.NumberTheory.Transcendence.Effective.PolyCode α → Prop) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) ↦ ec23517_9587_1_136 α h

@[reducible] noncomputable def ec23517_9587_1_265 :
    (α : Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → List.{0} (ec23517_9587_1_9 α) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) ↦ ec23517_9587_1_140 α h

@[reducible] noncomputable def ec23517_9587_1_266 :
    (α : Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → OAI.NumberTheory.Transcendence.Effective.PolyCode α → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) ↦ ec23517_9587_1_138 α h

@[reducible] noncomputable def ec23517_9587_1_267.{u_1} :
    (R : Type u_1) → (h : CommSemiring.{u_1} R) → (n : Nat) → @MvPolynomial.{0, u_1} (Fin n) R h → @MvPolynomial.{0, u_1} (Fin n) R h → Prop :=
  fun (R : Type u_1) (h : CommSemiring.{u_1} R) (n : Nat) ↦ ec23517_9587_1_161.{u_1} R h n

@[reducible] noncomputable def ec23517_9587_1_268.{u_1} :
    (R : Type u_1) → (h : CommSemiring.{u_1} R) → (n : Nat) → @MvPolynomial.{0, u_1} (Fin n) R h → @MvPolynomial.{0, u_1} (Fin n) R h → @MvPolynomial.{0, u_1} (Fin n) R h :=
  fun (R : Type u_1) (h : CommSemiring.{u_1} R) (n : Nat) ↦ ec23517_9587_1_155.{u_1} R h n

@[reducible] noncomputable def ec23517_9587_1_269.{u_1} :
    (R : Type u_1) → (h : CommSemiring.{u_1} R) → (n : Nat) → @MvPolynomial.{0, u_1} (Fin n) R h → @MvPolynomial.{0, u_1} (Fin n) R h → @MvPolynomial.{0, u_1} (Fin n) R h :=
  fun (R : Type u_1) (h : CommSemiring.{u_1} R) (n : Nat) (p : @MvPolynomial.{0, u_1} (Fin n) R h) ↦ ec23517_9587_1_268.{u_1} R h n p

@[reducible] noncomputable def ec23517_9587_1_272.{u_1} :
    (α : Type) → (R : Type u_1) → (h : CommSemiring.{u_1} R) → (α → R) → (n : Nat) → OAI.NumberTheory.Transcendence.Effective.PolyCode α → @MvPolynomial.{0, u_1} (Fin n) R h :=
  fun (α : Type) (R : Type u_1) (h : CommSemiring.{u_1} R) (dec : α → R) (n : Nat) ↦ ec23517_9587_1_167.{u_1} α R h dec n

@[reducible] noncomputable def ec23517_9587_1_273.{u_1} :
    (α : Type) → (R : Type u_1) → (h : CommSemiring.{u_1} R) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → (α → R) → (α → Prop) → (n : Nat) → @MvPolynomial.{0, u_1} (Fin n) R h → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type) (R : Type u_1) (h : CommSemiring.{u_1} R) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) (dec : α → R) (good : α → Prop) (n : Nat) (p : @MvPolynomial.{0, u_1} (Fin n) R h) ↦ ec23517_9587_1_264 α h_1 fun (l : OAI.NumberTheory.Transcendence.Effective.PolyCode α) ↦ And (ec23517_9587_1_267.{u_1} R h n (ec23517_9587_1_272.{u_1} α R h dec n l) p) (∀ (t : ec23517_9587_1_9 α), ec23517_9587_1_99 α l t → And (good (@ec23517_9587_1_4 α t)) (∀ (i : Nat), ec23517_9587_1_13 (@ec23517_9587_1_1 α t) i → ec23517_9587_1_6 i n))

@[reducible] noncomputable def ec23517_9587_1_274 :
    (α : Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → (OAI.NumberTheory.Transcendence.Effective.PolyCode α → Prop) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) ↦ ec23517_9587_1_264 α h

@[reducible] noncomputable def ec23517_9587_1_275 :
    (α : Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → OAI.NumberTheory.Transcendence.Effective.PolyCode α → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) ↦ ec23517_9587_1_266 α h

@[reducible] noncomputable def ec23517_9587_1_276 :
    (α : Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → (OAI.NumberTheory.Transcendence.Effective.PolyCode α → Prop) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) ↦ ec23517_9587_1_264 α h

@[reducible] noncomputable def ec23517_9587_1_277 :
    (α : Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → List.{0} (ec23517_9587_1_9 α) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) ↦ ec23517_9587_1_265 α h

@[reducible] noncomputable def ec23517_9587_1_278 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec23517_9587_1_162 token token_1

@[reducible] noncomputable def ec23517_9587_1_279.{u_1} :
    (R : Type u_1) → (h : CommSemiring.{u_1} R) → (n : Nat) → @MvPolynomial.{0, u_1} (Fin n) R h → @MvPolynomial.{0, u_1} (Fin n) R h → Prop :=
  fun (R : Type u_1) (h : CommSemiring.{u_1} R) (n : Nat) ↦ ec23517_9587_1_267.{u_1} R h n

@[reducible] noncomputable def ec23517_9587_1_280.{u_1} :
    (R : Type u_1) → (h : CommSemiring.{u_1} R) → (n : Nat) → @MvPolynomial.{0, u_1} (Fin n) R h → @MvPolynomial.{0, u_1} (Fin n) R h → @MvPolynomial.{0, u_1} (Fin n) R h :=
  fun (R : Type u_1) (h : CommSemiring.{u_1} R) (n : Nat) ↦ ec23517_9587_1_268.{u_1} R h n

@[reducible] noncomputable def ec23517_9587_1_281 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ OAI.NumberTheory.Transcendence.Effective.envMore (ec23517_9587_1_278 token token_1)

@[reducible] noncomputable def ec23517_9587_1_282.{u_1} :
    (R : Type u_1) → (h : CommSemiring.{u_1} R) → (n : Nat) → @MvPolynomial.{0, u_1} (Fin n) R h → @MvPolynomial.{0, u_1} (Fin n) R h → @MvPolynomial.{0, u_1} (Fin n) R h :=
  fun (R : Type u_1) (h : CommSemiring.{u_1} R) (n : Nat) (p : @MvPolynomial.{0, u_1} (Fin n) R h) ↦ ec23517_9587_1_269.{u_1} R h n p

@[reducible] noncomputable def ec23517_9587_1_284.{u_1} :
    (R : Type u_1) → (h : CommSemiring.{u_1} R) → (n : Nat) → @MvPolynomial.{0, u_1} (Fin n) R h → @MvPolynomial.{0, u_1} (Fin n) R h → @MvPolynomial.{0, u_1} (Fin n) R h :=
  fun (R : Type u_1) (h : CommSemiring.{u_1} R) (n : Nat) (p q : @MvPolynomial.{0, u_1} (Fin n) R h) ↦ ec23517_9587_1_282.{u_1} R h n p q

@[reducible] noncomputable def ec23517_9587_1_285.{u_1} :
    (α : Type) → (R : Type u_1) → (h : CommSemiring.{u_1} R) → (α → R) → (n : Nat) → OAI.NumberTheory.Transcendence.Effective.PolyCode α → @MvPolynomial.{0, u_1} (Fin n) R h :=
  fun (α : Type) (R : Type u_1) (h : CommSemiring.{u_1} R) (dec : α → R) (n : Nat) ↦ ec23517_9587_1_272.{u_1} α R h dec n

@[reducible] noncomputable def ec23517_9587_1_286.{u_1} :
    (α : Type) → (R : Type u_1) → (h : CommSemiring.{u_1} R) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → (α → R) → (α → Prop) → (n : Nat) → @MvPolynomial.{0, u_1} (Fin n) R h → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type) (R : Type u_1) (h : CommSemiring.{u_1} R) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) (dec : α → R) (good : α → Prop) (n : Nat) (p : @MvPolynomial.{0, u_1} (Fin n) R h) ↦ ec23517_9587_1_273.{u_1} α R h h_1 dec good n p

@[reducible] noncomputable def ec23517_9587_1_287.{u_1} :
    (R : Type u_1) → (h : CommSemiring.{u_1} R) → (n : Nat) → @MvPolynomial.{0, u_1} (Fin n) R h → @MvPolynomial.{0, u_1} (Fin n) R h → @MvPolynomial.{0, u_1} (Fin n) R h → Prop :=
  fun (R : Type u_1) (h : CommSemiring.{u_1} R) (n : Nat) (p q : @MvPolynomial.{0, u_1} (Fin n) R h) ↦ ec23517_9587_1_279.{u_1} R h n (ec23517_9587_1_284.{u_1} R h n p q)

@[reducible] noncomputable def ec23517_9587_1_288.{u_1} :
    (α : Type) → (R : Type u_1) → (h : CommSemiring.{u_1} R) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → (α → R) → (α → Prop) → (n : Nat) → @MvPolynomial.{0, u_1} (Fin n) R h → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type) (R : Type u_1) (h : CommSemiring.{u_1} R) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) (dec : α → R) (good : α → Prop) (n : Nat) (q : @MvPolynomial.{0, u_1} (Fin n) R h) ↦ ec23517_9587_1_276 α h_1 fun (l : OAI.NumberTheory.Transcendence.Effective.PolyCode α) ↦ And (ec23517_9587_1_279.{u_1} R h n (ec23517_9587_1_285.{u_1} α R h dec n l) q) (∀ (t : ec23517_9587_1_9 α), ec23517_9587_1_99 α l t → And (good (@ec23517_9587_1_4 α t)) (∀ (i : Nat), ec23517_9587_1_13 (@ec23517_9587_1_1 α t) i → ec23517_9587_1_6 i n))

@[reducible] noncomputable def ec23517_9587_1_289.{u_1} :
    (α : Type) → (R : Type u_1) → (h : CommSemiring.{u_1} R) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → (α → R) → (α → Prop) → (n : Nat) → @MvPolynomial.{0, u_1} (Fin n) R h → @MvPolynomial.{0, u_1} (Fin n) R h → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type) (R : Type u_1) (h : CommSemiring.{u_1} R) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) (dec : α → R) (good : α → Prop) (n : Nat) (p q : @MvPolynomial.{0, u_1} (Fin n) R h) ↦ ec23517_9587_1_276 α h_1 fun (l : OAI.NumberTheory.Transcendence.Effective.PolyCode α) ↦ And (ec23517_9587_1_279.{u_1} R h n (ec23517_9587_1_285.{u_1} α R h dec n l) (ec23517_9587_1_284.{u_1} R h n p q)) (∀ (t : ec23517_9587_1_9 α), ec23517_9587_1_99 α l t → And (good (@ec23517_9587_1_4 α t)) (∀ (i : Nat), ec23517_9587_1_13 (@ec23517_9587_1_1 α t) i → ec23517_9587_1_6 i n))

@[reducible] noncomputable def ec23517_9587_1_290.{u_1} :
    (α : Type) → (R : Type u_1) → (h : CommSemiring.{u_1} R) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → (α → R) → (α → Prop) → (n : Nat) → @MvPolynomial.{0, u_1} (Fin n) R h → @MvPolynomial.{0, u_1} (Fin n) R h → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type) (R : Type u_1) (h : CommSemiring.{u_1} R) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) (dec : α → R) (good : α → Prop) (n : Nat) (p q : @MvPolynomial.{0, u_1} (Fin n) R h) ↦ OAI.NumberTheory.Transcendence.Effective.eArrow (ec23517_9587_1_288.{u_1} α R h h_1 dec good n q) (ec23517_9587_1_289.{u_1} α R h h_1 dec good n p q)

@[reducible] noncomputable def ec23517_9587_1_291 :
    (α : Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → OAI.NumberTheory.Transcendence.Effective.PolyCode α → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) ↦ ec23517_9587_1_275 α h

@[reducible] noncomputable def ec23517_9587_1_292 :
    (α : Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → List.{0} (ec23517_9587_1_9 α) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) ↦ ec23517_9587_1_277 α h

@[reducible] noncomputable def ec23517_9587_1_293.{u_1} :
    (R : Type u_1) → (h : CommSemiring.{u_1} R) → (n : Nat) → @MvPolynomial.{0, u_1} (Fin n) R h → @MvPolynomial.{0, u_1} (Fin n) R h → @MvPolynomial.{0, u_1} (Fin n) R h :=
  fun (R : Type u_1) (h : CommSemiring.{u_1} R) (n : Nat) ↦ ec23517_9587_1_280.{u_1} R h n

@[reducible] noncomputable def ec23517_9587_1_294 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec23517_9587_1_281 token token_1 token_2

@[reducible] noncomputable def ec23517_9587_1_295.{u_1} :
    (R : Type u_1) → (h : CommSemiring.{u_1} R) → (n : Nat) → @MvPolynomial.{0, u_1} (Fin n) R h → @MvPolynomial.{0, u_1} (Fin n) R h → Prop :=
  fun (R : Type u_1) (h : CommSemiring.{u_1} R) (n : Nat) ↦ ec23517_9587_1_279.{u_1} R h n

@[reducible] noncomputable def ec23517_9587_1_296 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ OAI.NumberTheory.Transcendence.Effective.envMore (ec23517_9587_1_294 token token_1 token_2)

@[reducible] noncomputable def ec23517_9587_1_297.{u_1} :
    (R : Type u_1) → (h : CommSemiring.{u_1} R) → (n : Nat) → @MvPolynomial.{0, u_1} (Fin n) R h → @MvPolynomial.{0, u_1} (Fin n) R h → @MvPolynomial.{0, u_1} (Fin n) R h :=
  fun (R : Type u_1) (h : CommSemiring.{u_1} R) (n : Nat) (p q : @MvPolynomial.{0, u_1} (Fin n) R h) ↦ ec23517_9587_1_284.{u_1} R h n p q

@[reducible] noncomputable def ec23517_9587_1_298.{u_1} :
    (R : Type u_1) → (h : CommSemiring.{u_1} R) → (n : Nat) → @MvPolynomial.{0, u_1} (Fin n) R h → @MvPolynomial.{0, u_1} (Fin n) R h → @MvPolynomial.{0, u_1} (Fin n) R h → Prop :=
  fun (R : Type u_1) (h : CommSemiring.{u_1} R) (n : Nat) (p q : @MvPolynomial.{0, u_1} (Fin n) R h) ↦ ec23517_9587_1_287.{u_1} R h n p q

@[reducible] noncomputable def ec23517_9587_1_299.{u_1} :
    (α : Type) → (R : Type u_1) → (h : CommSemiring.{u_1} R) → (α → R) → (n : Nat) → OAI.NumberTheory.Transcendence.Effective.PolyCode α → @MvPolynomial.{0, u_1} (Fin n) R h :=
  fun (α : Type) (R : Type u_1) (h : CommSemiring.{u_1} R) (dec : α → R) (n : Nat) ↦ ec23517_9587_1_285.{u_1} α R h dec n

@[reducible] noncomputable def ec23517_9587_1_300.{u_1} :
    (α : Type) → (R : Type u_1) → (h : CommSemiring.{u_1} R) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → (α → R) → (α → Prop) → (n : Nat) → @MvPolynomial.{0, u_1} (Fin n) R h → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type) (R : Type u_1) (h : CommSemiring.{u_1} R) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) (dec : α → R) (good : α → Prop) (n : Nat) (q : @MvPolynomial.{0, u_1} (Fin n) R h) ↦ ec23517_9587_1_288.{u_1} α R h h_1 dec good n q

@[reducible] noncomputable def ec23517_9587_1_301.{u_1} :
    (α : Type) → (R : Type u_1) → (h : CommSemiring.{u_1} R) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → (α → R) → (α → Prop) → (n : Nat) → @MvPolynomial.{0, u_1} (Fin n) R h → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type) (R : Type u_1) (h : CommSemiring.{u_1} R) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) (dec : α → R) (good : α → Prop) (n : Nat) (p : @MvPolynomial.{0, u_1} (Fin n) R h) ↦ ec23517_9587_1_286.{u_1} α R h h_1 dec good n p

@[reducible] noncomputable def ec23517_9587_1_302.{u_1} :
    (α : Type) → (R : Type u_1) → (h : CommSemiring.{u_1} R) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → (α → R) → (α → Prop) → (n : Nat) → @MvPolynomial.{0, u_1} (Fin n) R h → @MvPolynomial.{0, u_1} (Fin n) R h → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type) (R : Type u_1) (h : CommSemiring.{u_1} R) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) (dec : α → R) (good : α → Prop) (n : Nat) (p q : @MvPolynomial.{0, u_1} (Fin n) R h) ↦ ec23517_9587_1_289.{u_1} α R h h_1 dec good n p q

@[reducible] noncomputable def ec23517_9587_1_303 :
    (α : Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → List.{0} (ec23517_9587_1_9 α) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) ↦ ec23517_9587_1_292 α h

@[reducible] noncomputable def ec23517_9587_1_304 :
    (α : Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → OAI.NumberTheory.Transcendence.Effective.PolyCode α → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) ↦ ec23517_9587_1_291 α h

@[reducible] noncomputable def ec23517_9587_1_305.{u_1} :
    (R : Type u_1) → (h : CommSemiring.{u_1} R) → (n : Nat) → @MvPolynomial.{0, u_1} (Fin n) R h → @MvPolynomial.{0, u_1} (Fin n) R h → Prop :=
  fun (R : Type u_1) (h : CommSemiring.{u_1} R) (n : Nat) ↦ ec23517_9587_1_295.{u_1} R h n

@[reducible] noncomputable def ec23517_9587_1_306.{u_1} :
    (R : Type u_1) → (h : CommSemiring.{u_1} R) → (n : Nat) → @MvPolynomial.{0, u_1} (Fin n) R h → @MvPolynomial.{0, u_1} (Fin n) R h → @MvPolynomial.{0, u_1} (Fin n) R h :=
  fun (R : Type u_1) (h : CommSemiring.{u_1} R) (n : Nat) ↦ ec23517_9587_1_293.{u_1} R h n

@[reducible] noncomputable def ec23517_9587_1_307 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec23517_9587_1_296 token token_1 token_2 token_3

@[reducible] noncomputable def ec23517_9587_1_308.{u_1} :
    (R : Type u_1) → (h : CommSemiring.{u_1} R) → (n : Nat) → @MvPolynomial.{0, u_1} (Fin n) R h → @MvPolynomial.{0, u_1} (Fin n) R h → @MvPolynomial.{0, u_1} (Fin n) R h → Prop :=
  fun (R : Type u_1) (h : CommSemiring.{u_1} R) (n : Nat) (p q : @MvPolynomial.{0, u_1} (Fin n) R h) ↦ ec23517_9587_1_298.{u_1} R h n p q

@[reducible] noncomputable def ec23517_9587_1_309.{u_1} :
    (R : Type u_1) → (h : CommSemiring.{u_1} R) → (n : Nat) → @MvPolynomial.{0, u_1} (Fin n) R h → @MvPolynomial.{0, u_1} (Fin n) R h → @MvPolynomial.{0, u_1} (Fin n) R h :=
  fun (R : Type u_1) (h : CommSemiring.{u_1} R) (n : Nat) (p q : @MvPolynomial.{0, u_1} (Fin n) R h) ↦ ec23517_9587_1_297.{u_1} R h n p q

@[reducible] noncomputable def ec23517_9587_1_310.{u_1} :
    (α : Type) → (R : Type u_1) → (h : CommSemiring.{u_1} R) → (α → R) → (n : Nat) → OAI.NumberTheory.Transcendence.Effective.PolyCode α → @MvPolynomial.{0, u_1} (Fin n) R h :=
  fun (α : Type) (R : Type u_1) (h : CommSemiring.{u_1} R) (dec : α → R) (n : Nat) ↦ ec23517_9587_1_299.{u_1} α R h dec n

@[reducible] noncomputable def ec23517_9587_1_311 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ OAI.NumberTheory.Transcendence.Effective.envMore (ec23517_9587_1_307 token token_1 token_2 token_3)

@[reducible] noncomputable def ec23517_9587_1_312.{u_1} :
    (α : Type) → (R : Type u_1) → (h : CommSemiring.{u_1} R) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → (α → R) → (α → Prop) → (n : Nat) → @MvPolynomial.{0, u_1} (Fin n) R h → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type) (R : Type u_1) (h : CommSemiring.{u_1} R) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) (dec : α → R) (good : α → Prop) (n : Nat) (p : @MvPolynomial.{0, u_1} (Fin n) R h) ↦ ec23517_9587_1_301.{u_1} α R h h_1 dec good n p

@[reducible] noncomputable def ec23517_9587_1_313.{u_1} :
    (α : Type) → (R : Type u_1) → (h : CommSemiring.{u_1} R) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → (α → R) → (α → Prop) → (n : Nat) → @MvPolynomial.{0, u_1} (Fin n) R h → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type) (R : Type u_1) (h : CommSemiring.{u_1} R) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) (dec : α → R) (good : α → Prop) (n : Nat) (q : @MvPolynomial.{0, u_1} (Fin n) R h) ↦ ec23517_9587_1_300.{u_1} α R h h_1 dec good n q

@[reducible] noncomputable def ec23517_9587_1_314.{u_1} :
    (α : Type) → (R : Type u_1) → (h : CommSemiring.{u_1} R) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → (α → R) → (α → Prop) → (n : Nat) → @MvPolynomial.{0, u_1} (Fin n) R h → @MvPolynomial.{0, u_1} (Fin n) R h → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type) (R : Type u_1) (h : CommSemiring.{u_1} R) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) (dec : α → R) (good : α → Prop) (n : Nat) (p q : @MvPolynomial.{0, u_1} (Fin n) R h) ↦ ec23517_9587_1_302.{u_1} α R h h_1 dec good n p q

@[reducible] noncomputable def ec23517_9587_1_315 :
    (α : Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → List.{0} (ec23517_9587_1_9 α) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) ↦ ec23517_9587_1_303 α h

@[reducible] noncomputable def ec23517_9587_1_316 :
    (α : Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → OAI.NumberTheory.Transcendence.Effective.PolyCode α → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) ↦ ec23517_9587_1_304 α h

@[reducible] noncomputable def ec23517_9587_1_317.{u_1} :
    (R : Type u_1) → (h : CommSemiring.{u_1} R) → (n : Nat) → @MvPolynomial.{0, u_1} (Fin n) R h → @MvPolynomial.{0, u_1} (Fin n) R h → @MvPolynomial.{0, u_1} (Fin n) R h :=
  fun (R : Type u_1) (h : CommSemiring.{u_1} R) (n : Nat) ↦ ec23517_9587_1_306.{u_1} R h n

@[reducible] noncomputable def ec23517_9587_1_318.{u_1} :
    (R : Type u_1) → (h : CommSemiring.{u_1} R) → (n : Nat) → @MvPolynomial.{0, u_1} (Fin n) R h → @MvPolynomial.{0, u_1} (Fin n) R h → Prop :=
  fun (R : Type u_1) (h : CommSemiring.{u_1} R) (n : Nat) ↦ ec23517_9587_1_305.{u_1} R h n

@[reducible] noncomputable def ec23517_9587_1_319 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec23517_9587_1_307 token token_1 token_2 token_3

@[reducible] noncomputable def ec23517_9587_1_320.{u_1} :
    (R : Type u_1) → (h : CommSemiring.{u_1} R) → (n : Nat) → @MvPolynomial.{0, u_1} (Fin n) R h → @MvPolynomial.{0, u_1} (Fin n) R h → @MvPolynomial.{0, u_1} (Fin n) R h → Prop :=
  fun (R : Type u_1) (h : CommSemiring.{u_1} R) (n : Nat) (p q : @MvPolynomial.{0, u_1} (Fin n) R h) ↦ ec23517_9587_1_308.{u_1} R h n p q

@[reducible] noncomputable def ec23517_9587_1_321.{u_1} :
    (α : Type) → (R : Type u_1) → (h : CommSemiring.{u_1} R) → (α → R) → (n : Nat) → OAI.NumberTheory.Transcendence.Effective.PolyCode α → @MvPolynomial.{0, u_1} (Fin n) R h :=
  fun (α : Type) (R : Type u_1) (h : CommSemiring.{u_1} R) (dec : α → R) (n : Nat) ↦ ec23517_9587_1_310.{u_1} α R h dec n

@[reducible] noncomputable def ec23517_9587_1_322 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 token_4 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec23517_9587_1_311 token token_1 token_2 token_3 token_4

@[reducible] noncomputable def ec23517_9587_1_323.{u_1} :
    (R : Type u_1) → (h : CommSemiring.{u_1} R) → (n : Nat) → @MvPolynomial.{0, u_1} (Fin n) R h → @MvPolynomial.{0, u_1} (Fin n) R h → @MvPolynomial.{0, u_1} (Fin n) R h :=
  fun (R : Type u_1) (h : CommSemiring.{u_1} R) (n : Nat) (p q : @MvPolynomial.{0, u_1} (Fin n) R h) ↦ ec23517_9587_1_309.{u_1} R h n p q

@[reducible] noncomputable def ec23517_9587_1_326 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EProg → OAI.NumberTheory.Transcendence.Effective.ETask → Prop :=
  fun (token token_1 token_2 token_3 token_4 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ OAI.NumberTheory.Transcendence.Effective.Runs (ec23517_9587_1_322 token token_1 token_2 token_3 token_4)

@[reducible] noncomputable def ec23517_9587_1_333.{u_1} :
    (α : Type) → (R : Type u_1) → (h : CommSemiring.{u_1} R) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → (α → R) → (α → Prop) → (n : Nat) → @MvPolynomial.{0, u_1} (Fin n) R h → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type) (R : Type u_1) (h : CommSemiring.{u_1} R) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) (dec : α → R) (good : α → Prop) (n : Nat) (p : @MvPolynomial.{0, u_1} (Fin n) R h) ↦ ec23517_9587_1_312.{u_1} α R h h_1 dec good n p

@[reducible] noncomputable def ec23517_9587_1_334.{u_1} :
    (α : Type) → (R : Type u_1) → (h : CommSemiring.{u_1} R) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → (α → R) → (α → Prop) → (n : Nat) → @MvPolynomial.{0, u_1} (Fin n) R h → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type) (R : Type u_1) (h : CommSemiring.{u_1} R) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) (dec : α → R) (good : α → Prop) (n : Nat) (q : @MvPolynomial.{0, u_1} (Fin n) R h) ↦ ec23517_9587_1_313.{u_1} α R h h_1 dec good n q

@[reducible] noncomputable def ec23517_9587_1_335.{u_1} :
    (α : Type) → (R : Type u_1) → (h : CommSemiring.{u_1} R) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → (α → R) → (α → Prop) → (n : Nat) → @MvPolynomial.{0, u_1} (Fin n) R h → @MvPolynomial.{0, u_1} (Fin n) R h → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type) (R : Type u_1) (h : CommSemiring.{u_1} R) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) (dec : α → R) (good : α → Prop) (n : Nat) (p q : @MvPolynomial.{0, u_1} (Fin n) R h) ↦ ec23517_9587_1_314.{u_1} α R h h_1 dec good n p q

@[reducible] noncomputable def ec23517_9587_1_336 :
    (α : Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → List.{0} (ec23517_9587_1_9 α) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) ↦ ec23517_9587_1_315 α h

@[reducible] noncomputable def ec23517_9587_1_337 :
    (α : Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → OAI.NumberTheory.Transcendence.Effective.PolyCode α → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) ↦ ec23517_9587_1_316 α h

@[reducible] noncomputable def ec23517_9587_1_338 :
    (α : Type) → OAI.NumberTheory.Transcendence.Effective.PolyCode α → OAI.NumberTheory.Transcendence.Effective.PolyCode α → OAI.NumberTheory.Transcendence.Effective.PolyCode α :=
  fun (α : Type) (l : OAI.NumberTheory.Transcendence.Effective.PolyCode α) ↦ ec23517_9587_1_107 α l

@[reducible] noncomputable def ec23517_9587_1_339 :
    (α : Type) → OAI.NumberTheory.Transcendence.Effective.PolyCode α → List.{0} (ec23517_9587_1_9 α) → List.{0} (ec23517_9587_1_9 α) :=
  fun (α : Type) (l : OAI.NumberTheory.Transcendence.Effective.PolyCode α) ↦ ec23517_9587_1_113 α l

@[reducible] noncomputable def ec23517_9587_1_340.{u_1} :
    (R : Type u_1) → (h : CommSemiring.{u_1} R) → (n : Nat) → @MvPolynomial.{0, u_1} (Fin n) R h → @MvPolynomial.{0, u_1} (Fin n) R h → Prop :=
  fun (R : Type u_1) (h : CommSemiring.{u_1} R) (n : Nat) ↦ ec23517_9587_1_318.{u_1} R h n

@[reducible] noncomputable def ec23517_9587_1_341 :
    (α : Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → OAI.NumberTheory.Transcendence.Effective.PolyCode α → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) (l : OAI.NumberTheory.Transcendence.Effective.PolyCode α) ↦ ec23517_9587_1_337 α h l

@[reducible] noncomputable def ec23517_9587_1_342.{u_1} :
    (R : Type u_1) → (h : CommSemiring.{u_1} R) → (n : Nat) → @MvPolynomial.{0, u_1} (Fin n) R h → @MvPolynomial.{0, u_1} (Fin n) R h → @MvPolynomial.{0, u_1} (Fin n) R h :=
  fun (R : Type u_1) (h : CommSemiring.{u_1} R) (n : Nat) ↦ ec23517_9587_1_317.{u_1} R h n

@[reducible] noncomputable def ec23517_9587_1_344.{u_1} :
    (α : Type) → (R : Type u_1) → (h : CommSemiring.{u_1} R) → (α → R) → (n : Nat) → OAI.NumberTheory.Transcendence.Effective.PolyCode α → @MvPolynomial.{0, u_1} (Fin n) R h :=
  fun (α : Type) (R : Type u_1) (h : CommSemiring.{u_1} R) (dec : α → R) (n : Nat) ↦ ec23517_9587_1_321.{u_1} α R h dec n

@[reducible] noncomputable def ec23517_9587_1_347.{u_1} :
    (R : Type u_1) → (h : CommSemiring.{u_1} R) → (n : Nat) → @MvPolynomial.{0, u_1} (Fin n) R h → @MvPolynomial.{0, u_1} (Fin n) R h → @MvPolynomial.{0, u_1} (Fin n) R h :=
  fun (R : Type u_1) (h : CommSemiring.{u_1} R) (n : Nat) (p q : @MvPolynomial.{0, u_1} (Fin n) R h) ↦ ec23517_9587_1_323.{u_1} R h n p q

@[reducible] noncomputable def ec23517_9587_1_348 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EProg → OAI.NumberTheory.Transcendence.Effective.ETask → Prop :=
  fun (token token_1 token_2 token_3 token_4 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec23517_9587_1_326 token token_1 token_2 token_3 token_4

@[reducible] noncomputable def ec23517_9587_1_349 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 token_4 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec23517_9587_1_322 token token_1 token_2 token_3 token_4

@[reducible] noncomputable def ec23517_9587_1_350.{u_1} :
    (R : Type u_1) → (h : CommSemiring.{u_1} R) → (n : Nat) → @MvPolynomial.{0, u_1} (Fin n) R h → @MvPolynomial.{0, u_1} (Fin n) R h → @MvPolynomial.{0, u_1} (Fin n) R h → Prop :=
  fun (R : Type u_1) (h : CommSemiring.{u_1} R) (n : Nat) (p q : @MvPolynomial.{0, u_1} (Fin n) R h) ↦ ec23517_9587_1_320.{u_1} R h n p q

@[reducible] noncomputable def ec23517_9587_1_352.{u_1} :
    (α : Type) → (R : Type u_1) → (h : CommSemiring.{u_1} R) → (α → R) → (n : Nat) → OAI.NumberTheory.Transcendence.Effective.PolyCode α → @MvPolynomial.{0, u_1} (Fin n) R h :=
  fun (α : Type) (R : Type u_1) (h : CommSemiring.{u_1} R) (dec : α → R) (n : Nat) (l : OAI.NumberTheory.Transcendence.Effective.PolyCode α) ↦ ec23517_9587_1_344.{u_1} α R h dec n l

@[reducible] noncomputable def ec23517_9587_1_353.{u_1} :
    (α : Type) → (R : Type u_1) → (h : CommSemiring.{u_1} R) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → (α → R) → (α → Prop) → (n : Nat) → @MvPolynomial.{0, u_1} (Fin n) R h → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type) (R : Type u_1) (h : CommSemiring.{u_1} R) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) (dec : α → R) (good : α → Prop) (n : Nat) (q : @MvPolynomial.{0, u_1} (Fin n) R h) ↦ ec23517_9587_1_334.{u_1} α R h h_1 dec good n q

@[reducible] noncomputable def ec23517_9587_1_354.{u_1} :
    (α : Type) → (R : Type u_1) → (h : CommSemiring.{u_1} R) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → (α → R) → (α → Prop) → (n : Nat) → @MvPolynomial.{0, u_1} (Fin n) R h → @MvPolynomial.{0, u_1} (Fin n) R h → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type) (R : Type u_1) (h : CommSemiring.{u_1} R) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) (dec : α → R) (good : α → Prop) (n : Nat) (p q : @MvPolynomial.{0, u_1} (Fin n) R h) ↦ ec23517_9587_1_335.{u_1} α R h h_1 dec good n p q

@[reducible] noncomputable def ec23517_9587_1_355.{u_1} :
    (α : Type) → (R : Type u_1) → (h : CommSemiring.{u_1} R) → (α → R) → (n : Nat) → OAI.NumberTheory.Transcendence.Effective.PolyCode α → @MvPolynomial.{0, u_1} (Fin n) R h → @MvPolynomial.{0, u_1} (Fin n) R h :=
  fun (α : Type) (R : Type u_1) (h : CommSemiring.{u_1} R) (dec : α → R) (n : Nat) (l : OAI.NumberTheory.Transcendence.Effective.PolyCode α) ↦ ec23517_9587_1_342.{u_1} R h n (ec23517_9587_1_352.{u_1} α R h dec n l)

@[reducible] noncomputable def ec23517_9587_1_356 :
    (α : Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → List.{0} (ec23517_9587_1_9 α) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) ↦ ec23517_9587_1_336 α h

@[reducible] noncomputable def ec23517_9587_1_357 :
    (α : Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → OAI.NumberTheory.Transcendence.Effective.PolyCode α → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) ↦ ec23517_9587_1_337 α h

@[reducible] noncomputable def ec23517_9587_1_358 :
    (α : Type) → OAI.NumberTheory.Transcendence.Effective.PolyCode α → OAI.NumberTheory.Transcendence.Effective.PolyCode α → OAI.NumberTheory.Transcendence.Effective.PolyCode α :=
  fun (α : Type) (l : OAI.NumberTheory.Transcendence.Effective.PolyCode α) ↦ ec23517_9587_1_338 α l

@[reducible] noncomputable def ec23517_9587_1_359 :
    (α : Type) → OAI.NumberTheory.Transcendence.Effective.PolyCode α → List.{0} (ec23517_9587_1_9 α) → List.{0} (ec23517_9587_1_9 α) :=
  fun (α : Type) (l : OAI.NumberTheory.Transcendence.Effective.PolyCode α) ↦ ec23517_9587_1_339 α l

@[reducible] noncomputable def ec23517_9587_1_360.{u_1} :
    (R : Type u_1) → (h : CommSemiring.{u_1} R) → (n : Nat) → @MvPolynomial.{0, u_1} (Fin n) R h → @MvPolynomial.{0, u_1} (Fin n) R h → Prop :=
  fun (R : Type u_1) (h : CommSemiring.{u_1} R) (n : Nat) ↦ ec23517_9587_1_340.{u_1} R h n

@[reducible] noncomputable def ec23517_9587_1_362.{u_1} :
    (R : Type u_1) → (h : CommSemiring.{u_1} R) → (n : Nat) → @MvPolynomial.{0, u_1} (Fin n) R h → @MvPolynomial.{0, u_1} (Fin n) R h → @MvPolynomial.{0, u_1} (Fin n) R h → Prop :=
  fun (R : Type u_1) (h : CommSemiring.{u_1} R) (n : Nat) (p q : @MvPolynomial.{0, u_1} (Fin n) R h) ↦ ec23517_9587_1_350.{u_1} R h n p q

@[reducible] noncomputable def ec23517_9587_1_363 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EProg → OAI.NumberTheory.Transcendence.Effective.ETask → Prop :=
  fun (token token_1 token_2 token_3 token_4 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec23517_9587_1_348 token token_1 token_2 token_3 token_4

@[reducible] noncomputable def ec23517_9587_1_364 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 token_4 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec23517_9587_1_349 token token_1 token_2 token_3 token_4

@[reducible] noncomputable def ec23517_9587_1_367.{u_1} :
    (R : Type u_1) → (h : CommSemiring.{u_1} R) → (n : Nat) → @MvPolynomial.{0, u_1} (Fin n) R h → @MvPolynomial.{0, u_1} (Fin n) R h → @MvPolynomial.{0, u_1} (Fin n) R h :=
  fun (R : Type u_1) (h : CommSemiring.{u_1} R) (n : Nat) (p q : @MvPolynomial.{0, u_1} (Fin n) R h) ↦ ec23517_9587_1_347.{u_1} R h n p q

@[reducible] noncomputable def ec23517_9587_1_368.{u_1} :
    (α : Type) → (R : Type u_1) → (h : CommSemiring.{u_1} R) → (α → R) → (n : Nat) → OAI.NumberTheory.Transcendence.Effective.PolyCode α → @MvPolynomial.{0, u_1} (Fin n) R h :=
  fun (α : Type) (R : Type u_1) (h : CommSemiring.{u_1} R) (dec : α → R) (n : Nat) ↦ ec23517_9587_1_344.{u_1} α R h dec n

@[reducible] noncomputable def ec23517_9587_1_369.{u_1} :
    (α : Type) → (R : Type u_1) → (h : CommSemiring.{u_1} R) → (α → R) → (n : Nat) → OAI.NumberTheory.Transcendence.Effective.PolyCode α → @MvPolynomial.{0, u_1} (Fin n) R h :=
  fun (α : Type) (R : Type u_1) (h : CommSemiring.{u_1} R) (dec : α → R) (n : Nat) (l : OAI.NumberTheory.Transcendence.Effective.PolyCode α) ↦ ec23517_9587_1_352.{u_1} α R h dec n l

@[reducible] noncomputable def ec23517_9587_1_370.{u_1} :
    (α : Type) → (R : Type u_1) → (h : CommSemiring.{u_1} R) → (α → R) → (n : Nat) → OAI.NumberTheory.Transcendence.Effective.PolyCode α → @MvPolynomial.{0, u_1} (Fin n) R h → @MvPolynomial.{0, u_1} (Fin n) R h :=
  fun (α : Type) (R : Type u_1) (h : CommSemiring.{u_1} R) (dec : α → R) (n : Nat) (l : OAI.NumberTheory.Transcendence.Effective.PolyCode α) ↦ ec23517_9587_1_355.{u_1} α R h dec n l

@[reducible] noncomputable def ec23517_9587_1_371.{u_1} :
    (α : Type) → (R : Type u_1) → (h : CommSemiring.{u_1} R) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → (α → R) → (α → Prop) → (n : Nat) → @MvPolynomial.{0, u_1} (Fin n) R h → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type) (R : Type u_1) (h : CommSemiring.{u_1} R) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) (dec : α → R) (good : α → Prop) (n : Nat) (q : @MvPolynomial.{0, u_1} (Fin n) R h) ↦ ec23517_9587_1_353.{u_1} α R h h_1 dec good n q

@[reducible] noncomputable def ec23517_9587_1_372.{u_1} :
    (α : Type) → (R : Type u_1) → (h : CommSemiring.{u_1} R) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → (α → R) → (α → Prop) → (n : Nat) → @MvPolynomial.{0, u_1} (Fin n) R h → @MvPolynomial.{0, u_1} (Fin n) R h → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type) (R : Type u_1) (h : CommSemiring.{u_1} R) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) (dec : α → R) (good : α → Prop) (n : Nat) (p q : @MvPolynomial.{0, u_1} (Fin n) R h) ↦ ec23517_9587_1_354.{u_1} α R h h_1 dec good n p q

@[reducible] noncomputable def ec23517_9587_1_373 :
    (α : Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → List.{0} (ec23517_9587_1_9 α) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) ↦ ec23517_9587_1_356 α h

@[reducible] noncomputable def ec23517_9587_1_374 :
    (α : Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → OAI.NumberTheory.Transcendence.Effective.PolyCode α → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) ↦ ec23517_9587_1_357 α h

@[reducible] noncomputable def ec23517_9587_1_375 :
    (α : Type) → OAI.NumberTheory.Transcendence.Effective.PolyCode α → List.{0} (ec23517_9587_1_9 α) → List.{0} (ec23517_9587_1_9 α) :=
  fun (α : Type) (l : OAI.NumberTheory.Transcendence.Effective.PolyCode α) ↦ ec23517_9587_1_359 α l

@[reducible] noncomputable def ec23517_9587_1_376 :
    (α : Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → OAI.NumberTheory.Transcendence.Effective.PolyCode α → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) (r : OAI.NumberTheory.Transcendence.Effective.PolyCode α) ↦ ec23517_9587_1_374 α h r

@[reducible] noncomputable def ec23517_9587_1_377 :
    (α : Type) → OAI.NumberTheory.Transcendence.Effective.PolyCode α → OAI.NumberTheory.Transcendence.Effective.PolyCode α → OAI.NumberTheory.Transcendence.Effective.PolyCode α :=
  fun (α : Type) (l r : OAI.NumberTheory.Transcendence.Effective.PolyCode α) ↦ ec23517_9587_1_358 α l r

@[reducible] noncomputable def ec23517_9587_1_378.{u_1} :
    (R : Type u_1) → (h : CommSemiring.{u_1} R) → (n : Nat) → @MvPolynomial.{0, u_1} (Fin n) R h → @MvPolynomial.{0, u_1} (Fin n) R h → Prop :=
  fun (R : Type u_1) (h : CommSemiring.{u_1} R) (n : Nat) ↦ ec23517_9587_1_360.{u_1} R h n

@[reducible] noncomputable def ec23517_9587_1_379 :
    (α : Type) → OAI.NumberTheory.Transcendence.Effective.PolyCode α → OAI.NumberTheory.Transcendence.Effective.PolyCode α → List.{0} (ec23517_9587_1_9 α) :=
  fun (α : Type) (l r : OAI.NumberTheory.Transcendence.Effective.PolyCode α) ↦ ec23517_9587_1_375 α l r

@[reducible] noncomputable def ec23517_9587_1_380.{u_1} :
    (R : Type u_1) → (h : CommSemiring.{u_1} R) → (n : Nat) → @MvPolynomial.{0, u_1} (Fin n) R h → @MvPolynomial.{0, u_1} (Fin n) R h → @MvPolynomial.{0, u_1} (Fin n) R h → Prop :=
  fun (R : Type u_1) (h : CommSemiring.{u_1} R) (n : Nat) (p q : @MvPolynomial.{0, u_1} (Fin n) R h) ↦ ec23517_9587_1_362.{u_1} R h n p q

@[reducible] noncomputable def ec23517_9587_1_381 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EProg → OAI.NumberTheory.Transcendence.Effective.ETask → Prop :=
  fun (token token_1 token_2 token_3 token_4 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec23517_9587_1_363 token token_1 token_2 token_3 token_4

@[reducible] noncomputable def ec23517_9587_1_382.{u_1} :
    (R : Type u_1) → (h : CommSemiring.{u_1} R) → (n : Nat) → @MvPolynomial.{0, u_1} (Fin n) R h → @MvPolynomial.{0, u_1} (Fin n) R h → @MvPolynomial.{0, u_1} (Fin n) R h :=
  fun (R : Type u_1) (h : CommSemiring.{u_1} R) (n : Nat) (p q : @MvPolynomial.{0, u_1} (Fin n) R h) ↦ ec23517_9587_1_367.{u_1} R h n p q

@[reducible] noncomputable def ec23517_9587_1_383.{u_1} :
    (α : Type) → (R : Type u_1) → (h : CommSemiring.{u_1} R) → (α → R) → (n : Nat) → OAI.NumberTheory.Transcendence.Effective.PolyCode α → @MvPolynomial.{0, u_1} (Fin n) R h :=
  fun (α : Type) (R : Type u_1) (h : CommSemiring.{u_1} R) (dec : α → R) (n : Nat) ↦ ec23517_9587_1_368.{u_1} α R h dec n

@[reducible] noncomputable def ec23517_9587_1_385 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 token_4 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec23517_9587_1_364 token token_1 token_2 token_3 token_4

@[reducible] noncomputable def ec23517_9587_1_387 :
    (α : Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → OAI.NumberTheory.Transcendence.Effective.PolyCode α → OAI.NumberTheory.Transcendence.Effective.PolyCode α → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) (l r : OAI.NumberTheory.Transcendence.Effective.PolyCode α) ↦ ec23517_9587_1_374 α h (ec23517_9587_1_377 α l r)

@[reducible] noncomputable def ec23517_9587_1_388.{u_1} :
    (α : Type) → (R : Type u_1) → (h : CommSemiring.{u_1} R) → (α → R) → (n : Nat) → OAI.NumberTheory.Transcendence.Effective.PolyCode α → @MvPolynomial.{0, u_1} (Fin n) R h → @MvPolynomial.{0, u_1} (Fin n) R h :=
  fun (α : Type) (R : Type u_1) (h : CommSemiring.{u_1} R) (dec : α → R) (n : Nat) (l : OAI.NumberTheory.Transcendence.Effective.PolyCode α) ↦ ec23517_9587_1_370.{u_1} α R h dec n l

@[reducible] noncomputable def ec23517_9587_1_389.{u_1} :
    (α : Type) → (R : Type u_1) → (h : CommSemiring.{u_1} R) → (α → R) → (n : Nat) → OAI.NumberTheory.Transcendence.Effective.PolyCode α → @MvPolynomial.{0, u_1} (Fin n) R h :=
  fun (α : Type) (R : Type u_1) (h : CommSemiring.{u_1} R) (dec : α → R) (n : Nat) (l : OAI.NumberTheory.Transcendence.Effective.PolyCode α) ↦ ec23517_9587_1_369.{u_1} α R h dec n l

@[reducible] noncomputable def ec23517_9587_1_390.{u_1} :
    (α : Type) → (R : Type u_1) → (h : CommSemiring.{u_1} R) → (α → R) → (n : Nat) → OAI.NumberTheory.Transcendence.Effective.PolyCode α → @MvPolynomial.{0, u_1} (Fin n) R h :=
  fun (α : Type) (R : Type u_1) (h : CommSemiring.{u_1} R) (dec : α → R) (n : Nat) (r : OAI.NumberTheory.Transcendence.Effective.PolyCode α) ↦ ec23517_9587_1_383.{u_1} α R h dec n r

@[reducible] noncomputable def ec23517_9587_1_391.{u_1} :
    (α : Type) → (R : Type u_1) → (h : CommSemiring.{u_1} R) → (α → R) → (n : Nat) → OAI.NumberTheory.Transcendence.Effective.PolyCode α → OAI.NumberTheory.Transcendence.Effective.PolyCode α → @MvPolynomial.{0, u_1} (Fin n) R h :=
  fun (α : Type) (R : Type u_1) (h : CommSemiring.{u_1} R) (dec : α → R) (n : Nat) (l r : OAI.NumberTheory.Transcendence.Effective.PolyCode α) ↦ ec23517_9587_1_383.{u_1} α R h dec n (ec23517_9587_1_377 α l r)

@[reducible] noncomputable def ec23517_9587_1_392.{u_1} :
    (α : Type) → (R : Type u_1) → (h : CommSemiring.{u_1} R) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → (α → R) → (α → Prop) → (n : Nat) → @MvPolynomial.{0, u_1} (Fin n) R h → @MvPolynomial.{0, u_1} (Fin n) R h → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type) (R : Type u_1) (h : CommSemiring.{u_1} R) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) (dec : α → R) (good : α → Prop) (n : Nat) (p q : @MvPolynomial.{0, u_1} (Fin n) R h) ↦ ec23517_9587_1_372.{u_1} α R h h_1 dec good n p q

@[reducible] noncomputable def ec23517_9587_1_393.{u_1} :
    (α : Type) → (R : Type u_1) → (h : CommSemiring.{u_1} R) → (α → R) → (n : Nat) → OAI.NumberTheory.Transcendence.Effective.PolyCode α → OAI.NumberTheory.Transcendence.Effective.PolyCode α → @MvPolynomial.{0, u_1} (Fin n) R h → Prop :=
  fun (α : Type) (R : Type u_1) (h : CommSemiring.{u_1} R) (dec : α → R) (n : Nat) (l r : OAI.NumberTheory.Transcendence.Effective.PolyCode α) ↦ ec23517_9587_1_378.{u_1} R h n (ec23517_9587_1_391.{u_1} α R h dec n l r)

@[reducible] noncomputable def ec23517_9587_1_394 :
    (α : Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → List.{0} (ec23517_9587_1_9 α) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) ↦ ec23517_9587_1_373 α h

@[reducible] noncomputable def ec23517_9587_1_395.{u_1} :
    (R : Type u_1) → (h : CommSemiring.{u_1} R) → (n : Nat) → @MvPolynomial.{0, u_1} (Fin n) R h → @MvPolynomial.{0, u_1} (Fin n) R h → Prop :=
  fun (R : Type u_1) (h : CommSemiring.{u_1} R) (n : Nat) ↦ ec23517_9587_1_378.{u_1} R h n

@[reducible] noncomputable def ec23517_9587_1_396 :
    (α : Type) → OAI.NumberTheory.Transcendence.Effective.PolyCode α → OAI.NumberTheory.Transcendence.Effective.PolyCode α → List.{0} (ec23517_9587_1_9 α) :=
  fun (α : Type) (l r : OAI.NumberTheory.Transcendence.Effective.PolyCode α) ↦ ec23517_9587_1_379 α l r

@[reducible] noncomputable def ec23517_9587_1_397 :
    (α : Type) → OAI.NumberTheory.Transcendence.Effective.PolyCode α → OAI.NumberTheory.Transcendence.Effective.PolyCode α → OAI.NumberTheory.Transcendence.Effective.PolyCode α :=
  fun (α : Type) (l r : OAI.NumberTheory.Transcendence.Effective.PolyCode α) ↦ ec23517_9587_1_377 α l r

@[reducible] noncomputable def ec23517_9587_1_398 :
    (α : Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → OAI.NumberTheory.Transcendence.Effective.PolyCode α → OAI.NumberTheory.Transcendence.Effective.PolyCode α → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) (l r : OAI.NumberTheory.Transcendence.Effective.PolyCode α) ↦ ec23517_9587_1_387 α h l r

@[reducible] noncomputable def ec23517_9587_1_399 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 token_4 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec23517_9587_1_385 token token_1 token_2 token_3 token_4

@[reducible] noncomputable def ec23517_9587_1_400.{u_1} :
    (R : Type u_1) → (h : CommSemiring.{u_1} R) → (n : Nat) → @MvPolynomial.{0, u_1} (Fin n) R h → @MvPolynomial.{0, u_1} (Fin n) R h → @MvPolynomial.{0, u_1} (Fin n) R h :=
  fun (R : Type u_1) (h : CommSemiring.{u_1} R) (n : Nat) (p q : @MvPolynomial.{0, u_1} (Fin n) R h) ↦ ec23517_9587_1_382.{u_1} R h n p q

@[reducible] noncomputable def ec23517_9587_1_403.{u_1} :
    (R : Type u_1) → (h : CommSemiring.{u_1} R) → (n : Nat) → @MvPolynomial.{0, u_1} (Fin n) R h → @MvPolynomial.{0, u_1} (Fin n) R h → @MvPolynomial.{0, u_1} (Fin n) R h → Prop :=
  fun (R : Type u_1) (h : CommSemiring.{u_1} R) (n : Nat) (p q : @MvPolynomial.{0, u_1} (Fin n) R h) ↦ ec23517_9587_1_380.{u_1} R h n p q

@[reducible] noncomputable def ec23517_9587_1_404.{u_1} :
    (α : Type) → (R : Type u_1) → (h : CommSemiring.{u_1} R) → (α → R) → (n : Nat) → OAI.NumberTheory.Transcendence.Effective.PolyCode α → @MvPolynomial.{0, u_1} (Fin n) R h → @MvPolynomial.{0, u_1} (Fin n) R h :=
  fun (α : Type) (R : Type u_1) (h : CommSemiring.{u_1} R) (dec : α → R) (n : Nat) (l : OAI.NumberTheory.Transcendence.Effective.PolyCode α) ↦ ec23517_9587_1_388.{u_1} α R h dec n l

@[reducible] noncomputable def ec23517_9587_1_405.{u_1} :
    (α : Type) → (R : Type u_1) → (h : CommSemiring.{u_1} R) → (α → R) → (n : Nat) → OAI.NumberTheory.Transcendence.Effective.PolyCode α → @MvPolynomial.{0, u_1} (Fin n) R h :=
  fun (α : Type) (R : Type u_1) (h : CommSemiring.{u_1} R) (dec : α → R) (n : Nat) (l : OAI.NumberTheory.Transcendence.Effective.PolyCode α) ↦ ec23517_9587_1_389.{u_1} α R h dec n l

@[reducible] noncomputable def ec23517_9587_1_406.{u_1} :
    (α : Type) → (R : Type u_1) → (h : CommSemiring.{u_1} R) → (α → R) → (n : Nat) → OAI.NumberTheory.Transcendence.Effective.PolyCode α → @MvPolynomial.{0, u_1} (Fin n) R h :=
  fun (α : Type) (R : Type u_1) (h : CommSemiring.{u_1} R) (dec : α → R) (n : Nat) (r : OAI.NumberTheory.Transcendence.Effective.PolyCode α) ↦ ec23517_9587_1_390.{u_1} α R h dec n r

@[reducible] noncomputable def ec23517_9587_1_407.{u_1} :
    (α : Type) → (R : Type u_1) → (h : CommSemiring.{u_1} R) → (α → R) → (n : Nat) → OAI.NumberTheory.Transcendence.Effective.PolyCode α → OAI.NumberTheory.Transcendence.Effective.PolyCode α → @MvPolynomial.{0, u_1} (Fin n) R h :=
  fun (α : Type) (R : Type u_1) (h : CommSemiring.{u_1} R) (dec : α → R) (n : Nat) (l r : OAI.NumberTheory.Transcendence.Effective.PolyCode α) ↦ ec23517_9587_1_391.{u_1} α R h dec n l r

@[reducible] noncomputable def ec23517_9587_1_408.{u_1} :
    (α : Type) → (R : Type u_1) → (h : CommSemiring.{u_1} R) → (α → R) → (n : Nat) → OAI.NumberTheory.Transcendence.Effective.PolyCode α → OAI.NumberTheory.Transcendence.Effective.PolyCode α → @MvPolynomial.{0, u_1} (Fin n) R h → Prop :=
  fun (α : Type) (R : Type u_1) (h : CommSemiring.{u_1} R) (dec : α → R) (n : Nat) (l r : OAI.NumberTheory.Transcendence.Effective.PolyCode α) ↦ ec23517_9587_1_393.{u_1} α R h dec n l r

@[reducible] noncomputable def ec23517_9587_1_409.{u_1} :
    (R : Type u_1) → (h : CommSemiring.{u_1} R) → (n : Nat) → @MvPolynomial.{0, u_1} (Fin n) R h → @MvPolynomial.{0, u_1} (Fin n) R h → Prop :=
  fun (R : Type u_1) (h : CommSemiring.{u_1} R) (n : Nat) ↦ ec23517_9587_1_395.{u_1} R h n

@[reducible] noncomputable def ec23517_9587_1_410 :
    (α : Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → List.{0} (ec23517_9587_1_9 α) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) ↦ ec23517_9587_1_140 α h

@[reducible] noncomputable def ec23517_9587_1_411 :
    (α : Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (Prod.{0, 0} (List.{0} Nat) α) :=
  fun (α : Type) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) ↦ ec23517_9587_1_137 α h

@[reducible] noncomputable def ec23517_9587_1_412 :
    (α : Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → OAI.NumberTheory.Transcendence.Effective.PolyCode α → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) ↦ ec23517_9587_1_138 α h

@[reducible] noncomputable def ec23517_9587_1_413 :
    (α : Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → (OAI.NumberTheory.Transcendence.Effective.PolyCode α → Prop) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) ↦ ec23517_9587_1_136 α h

@[reducible] noncomputable def ec23517_9587_1_414 :
    (α : Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → ec23517_9587_1_9 α → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) ↦ ec23517_9587_1_135 α h

@[reducible] noncomputable def ec23517_9587_1_415.{u_1} :
    (R : Type u_1) → (h : CommSemiring.{u_1} R) → (n : Nat) → Fin n → @MvPolynomial.{0, u_1} (Fin n) R h :=
  fun (R : Type u_1) (h : CommSemiring.{u_1} R) (n : Nat) ↦ ec23517_9587_1_151.{u_1} R h n

@[reducible] noncomputable def ec23517_9587_1_416.{u_1} :
    (R : Type u_1) → (h : CommSemiring.{u_1} R) → (n : Nat) → @MvPolynomial.{0, u_1} (Fin n) R h → @MvPolynomial.{0, u_1} (Fin n) R h → @MvPolynomial.{0, u_1} (Fin n) R h :=
  fun (R : Type u_1) (h : CommSemiring.{u_1} R) (n : Nat) ↦ ec23517_9587_1_150.{u_1} R h n

@[reducible] noncomputable def ec23517_9587_1_418.{u_1} :
    (R : Type u_1) → (h : CommSemiring.{u_1} R) → (n : Nat) → @MvPolynomial.{0, u_1} (Fin n) R h → @MvPolynomial.{0, u_1} (Fin n) R h → Prop :=
  fun (R : Type u_1) (h : CommSemiring.{u_1} R) (n : Nat) ↦ ec23517_9587_1_161.{u_1} R h n

@[reducible] noncomputable def ec23517_9587_1_419.{u_1} :
    (R : Type u_1) → (h : CommSemiring.{u_1} R) → (n : Nat) → @MvPolynomial.{0, u_1} (Fin n) R h → @MvPolynomial.{0, u_1} (Fin n) R h → @MvPolynomial.{0, u_1} (Fin n) R h :=
  fun (R : Type u_1) (h : CommSemiring.{u_1} R) (n : Nat) (p : @MvPolynomial.{0, u_1} (Fin n) R h) ↦ ec23517_9587_1_416.{u_1} R h n p

@[reducible] noncomputable def ec23517_9587_1_420.{u_1} :
    (α : Type) → (R : Type u_1) → (h : CommSemiring.{u_1} R) → (α → R) → (n : Nat) → OAI.NumberTheory.Transcendence.Effective.PolyCode α → @MvPolynomial.{0, u_1} (Fin n) R h :=
  fun (α : Type) (R : Type u_1) (h : CommSemiring.{u_1} R) (dec : α → R) (n : Nat) ↦ ec23517_9587_1_167.{u_1} α R h dec n

@[reducible] noncomputable def ec23517_9587_1_422.{u_1} :
    (α : Type) → (R : Type u_1) → (h : CommSemiring.{u_1} R) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → (α → R) → (α → Prop) → (n : Nat) → @MvPolynomial.{0, u_1} (Fin n) R h → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type) (R : Type u_1) (h : CommSemiring.{u_1} R) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) (dec : α → R) (good : α → Prop) (n : Nat) (p : @MvPolynomial.{0, u_1} (Fin n) R h) ↦ ec23517_9587_1_413 α h_1 fun (l : OAI.NumberTheory.Transcendence.Effective.PolyCode α) ↦ And (ec23517_9587_1_418.{u_1} R h n (ec23517_9587_1_420.{u_1} α R h dec n l) p) (∀ (t : ec23517_9587_1_9 α), ec23517_9587_1_99 α l t → And (good (@ec23517_9587_1_4 α t)) (∀ (i : Nat), ec23517_9587_1_13 (@ec23517_9587_1_1 α t) i → ec23517_9587_1_6 i n))

@[reducible] noncomputable def ec23517_9587_1_423 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec23517_9587_1_162 token token_1

@[reducible] noncomputable def ec23517_9587_1_424 :
    (α : Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (Prod.{0, 0} (List.{0} Nat) α) :=
  fun (α : Type) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) ↦ ec23517_9587_1_411 α h

@[reducible] noncomputable def ec23517_9587_1_425 :
    (n : Nat) → Fin n → Nat :=
  fun (n : Nat) (i : Fin n) ↦ @Fin.val n i

@[reducible] noncomputable def ec23517_9587_1_426 :
    (α : Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → List.{0} (ec23517_9587_1_9 α) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) ↦ ec23517_9587_1_410 α h

@[reducible] noncomputable def ec23517_9587_1_427 :
    (α : Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → ec23517_9587_1_9 α → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) ↦ ec23517_9587_1_414 α h

@[reducible] noncomputable def ec23517_9587_1_428 :
    (α : Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → OAI.NumberTheory.Transcendence.Effective.PolyCode α → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) ↦ ec23517_9587_1_412 α h

@[reducible] noncomputable def ec23517_9587_1_429 :
    (n : Nat) → Fin n → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (n : Nat) (i : Fin n) ↦ ec23517_9587_1_84 n i

@[reducible] noncomputable def ec23517_9587_1_430.{u_1} :
    (R : Type u_1) → (h : CommSemiring.{u_1} R) → (n : Nat) → @MvPolynomial.{0, u_1} (Fin n) R h → @MvPolynomial.{0, u_1} (Fin n) R h → @MvPolynomial.{0, u_1} (Fin n) R h :=
  fun (R : Type u_1) (h : CommSemiring.{u_1} R) (n : Nat) ↦ ec23517_9587_1_416.{u_1} R h n

@[reducible] noncomputable def ec23517_9587_1_432 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ OAI.NumberTheory.Transcendence.Effective.envMore (ec23517_9587_1_423 token token_1)

@[reducible] noncomputable def ec23517_9587_1_433.{u_1} :
    (R : Type u_1) → (h : CommSemiring.{u_1} R) → (n : Nat) → @MvPolynomial.{0, u_1} (Fin n) R h → @MvPolynomial.{0, u_1} (Fin n) R h → Prop :=
  fun (R : Type u_1) (h : CommSemiring.{u_1} R) (n : Nat) ↦ ec23517_9587_1_418.{u_1} R h n

@[reducible] noncomputable def ec23517_9587_1_434 :
    (n : Nat) → Fin n → List.{0} Nat → List.{0} Nat :=
  fun (n : Nat) (i : Fin n) ↦ @List.cons.{0} Nat (ec23517_9587_1_425 n i)

@[reducible] noncomputable def ec23517_9587_1_435.{u_1} :
    (R : Type u_1) → (h : CommSemiring.{u_1} R) → (n : Nat) → Fin n → @MvPolynomial.{0, u_1} (Fin n) R h :=
  fun (R : Type u_1) (h : CommSemiring.{u_1} R) (n : Nat) (i : Fin n) ↦ ec23517_9587_1_415.{u_1} R h n i

@[reducible] noncomputable def ec23517_9587_1_436 :
    (n : Nat) → Fin n → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (n : Nat) (i : Fin n) ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{1} Nat OAI.NumberTheory.Transcendence.Effective.repNat (ec23517_9587_1_425 n i)

@[reducible] noncomputable def ec23517_9587_1_437.{u_1} :
    (α : Type) → (R : Type u_1) → (h : CommSemiring.{u_1} R) → (α → R) → (n : Nat) → OAI.NumberTheory.Transcendence.Effective.PolyCode α → @MvPolynomial.{0, u_1} (Fin n) R h :=
  fun (α : Type) (R : Type u_1) (h : CommSemiring.{u_1} R) (dec : α → R) (n : Nat) ↦ ec23517_9587_1_420.{u_1} α R h dec n

@[reducible] noncomputable def ec23517_9587_1_438.{u_1} :
    (α : Type) → (R : Type u_1) → (h : CommSemiring.{u_1} R) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → (α → R) → (α → Prop) → (n : Nat) → @MvPolynomial.{0, u_1} (Fin n) R h → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type) (R : Type u_1) (h : CommSemiring.{u_1} R) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) (dec : α → R) (good : α → Prop) (n : Nat) (p : @MvPolynomial.{0, u_1} (Fin n) R h) ↦ ec23517_9587_1_422.{u_1} α R h h_1 dec good n p

@[reducible] noncomputable def ec23517_9587_1_439.{u_1} :
    (R : Type u_1) → (h : CommSemiring.{u_1} R) → (n : Nat) → @MvPolynomial.{0, u_1} (Fin n) R h → Fin n → @MvPolynomial.{0, u_1} (Fin n) R h :=
  fun (R : Type u_1) (h : CommSemiring.{u_1} R) (n : Nat) (p : @MvPolynomial.{0, u_1} (Fin n) R h) (i : Fin n) ↦ ec23517_9587_1_419.{u_1} R h n p (ec23517_9587_1_435.{u_1} R h n i)

@[reducible] noncomputable def ec23517_9587_1_440 :
    (α : Type) → (n : Nat) → Fin n → ec23517_9587_1_9 α → Prod.{0, 0} (List.{0} Nat) α :=
  fun (α : Type) (n : Nat) (i : Fin n) (t : ec23517_9587_1_9 α) ↦ @ec23517_9587_1_2 α (ec23517_9587_1_434 n i (@ec23517_9587_1_1 α t)) (@ec23517_9587_1_4 α t)

@[reducible] noncomputable def ec23517_9587_1_441 :
    (α : Type) → (n : Nat) → Fin n → List.{0} (ec23517_9587_1_9 α) → List.{0} (ec23517_9587_1_9 α) :=
  fun (α : Type) (n : Nat) (i : Fin n) ↦ ec23517_9587_1_85 α (ec23517_9587_1_440 α n i)

@[reducible] noncomputable def ec23517_9587_1_442.{u_1} :
    (α : Type) → (R : Type u_1) → (h : CommSemiring.{u_1} R) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → (α → R) → (α → Prop) → (n : Nat) → @MvPolynomial.{0, u_1} (Fin n) R h → Fin n → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type) (R : Type u_1) (h : CommSemiring.{u_1} R) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) (dec : α → R) (good : α → Prop) (n : Nat) (p : @MvPolynomial.{0, u_1} (Fin n) R h) (i : Fin n) ↦ ec23517_9587_1_413 α h_1 fun (l : OAI.NumberTheory.Transcendence.Effective.PolyCode α) ↦ And (ec23517_9587_1_433.{u_1} R h n (ec23517_9587_1_437.{u_1} α R h dec n l) (ec23517_9587_1_439.{u_1} R h n p i)) (∀ (t : ec23517_9587_1_9 α), ec23517_9587_1_99 α l t → And (good (@ec23517_9587_1_4 α t)) (∀ (i : Nat), ec23517_9587_1_13 (@ec23517_9587_1_1 α t) i → ec23517_9587_1_6 i n))

@[reducible] noncomputable def ec23517_9587_1_443 :
    (α : Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → ec23517_9587_1_9 α → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) ↦ ec23517_9587_1_427 α h

@[reducible] noncomputable def ec23517_9587_1_444 :
    (n : Nat) → Fin n → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (n : Nat) (i : Fin n) ↦ ec23517_9587_1_429 n i

@[reducible] noncomputable def ec23517_9587_1_445 :
    (α : Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → List.{0} (ec23517_9587_1_9 α) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) ↦ ec23517_9587_1_426 α h

@[reducible] noncomputable def ec23517_9587_1_446 :
    (α : Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (Prod.{0, 0} (List.{0} Nat) α) :=
  fun (α : Type) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) ↦ ec23517_9587_1_424 α h

@[reducible] noncomputable def ec23517_9587_1_447 :
    (n : Nat) → Fin n → Nat :=
  fun (n : Nat) (i : Fin n) ↦ ec23517_9587_1_425 n i

@[reducible] noncomputable def ec23517_9587_1_448 :
    (n : Nat) → Fin n → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (n : Nat) (i : Fin n) ↦ ec23517_9587_1_436 n i

@[reducible] noncomputable def ec23517_9587_1_449 :
    (α : Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → OAI.NumberTheory.Transcendence.Effective.PolyCode α → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) ↦ ec23517_9587_1_428 α h

@[reducible] noncomputable def ec23517_9587_1_450 :
    (n : Nat) → Fin n → List.{0} Nat → List.{0} Nat :=
  fun (n : Nat) (i : Fin n) ↦ ec23517_9587_1_434 n i

@[reducible] noncomputable def ec23517_9587_1_451 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec23517_9587_1_432 token token_1 token_2

@[reducible] noncomputable def ec23517_9587_1_452 :
    (α : Type) → (n : Nat) → Fin n → List.{0} (ec23517_9587_1_9 α) → List.{0} (ec23517_9587_1_9 α) :=
  fun (α : Type) (n : Nat) (i : Fin n) ↦ ec23517_9587_1_441 α n i

@[reducible] noncomputable def ec23517_9587_1_453 :
    (α : Type) → (n : Nat) → Fin n → ec23517_9587_1_9 α → Prod.{0, 0} (List.{0} Nat) α :=
  fun (α : Type) (n : Nat) (i : Fin n) ↦ ec23517_9587_1_440 α n i

@[reducible] noncomputable def ec23517_9587_1_454.{u_1} :
    (R : Type u_1) → (h : CommSemiring.{u_1} R) → (n : Nat) → @MvPolynomial.{0, u_1} (Fin n) R h → @MvPolynomial.{0, u_1} (Fin n) R h → Prop :=
  fun (R : Type u_1) (h : CommSemiring.{u_1} R) (n : Nat) ↦ ec23517_9587_1_433.{u_1} R h n

@[reducible] noncomputable def ec23517_9587_1_455.{u_1} :
    (R : Type u_1) → (h : CommSemiring.{u_1} R) → (n : Nat) → @MvPolynomial.{0, u_1} (Fin n) R h → @MvPolynomial.{0, u_1} (Fin n) R h → @MvPolynomial.{0, u_1} (Fin n) R h :=
  fun (R : Type u_1) (h : CommSemiring.{u_1} R) (n : Nat) ↦ ec23517_9587_1_430.{u_1} R h n

@[reducible] noncomputable def ec23517_9587_1_457 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ OAI.NumberTheory.Transcendence.Effective.envMore (ec23517_9587_1_451 token token_1 token_2)

@[reducible] noncomputable def ec23517_9587_1_458.{u_1} :
    (R : Type u_1) → (h : CommSemiring.{u_1} R) → (n : Nat) → Fin n → @MvPolynomial.{0, u_1} (Fin n) R h :=
  fun (R : Type u_1) (h : CommSemiring.{u_1} R) (n : Nat) (i : Fin n) ↦ ec23517_9587_1_435.{u_1} R h n i

@[reducible] noncomputable def ec23517_9587_1_459.{u_1} :
    (α : Type) → (R : Type u_1) → (h : CommSemiring.{u_1} R) → (α → R) → (n : Nat) → OAI.NumberTheory.Transcendence.Effective.PolyCode α → @MvPolynomial.{0, u_1} (Fin n) R h :=
  fun (α : Type) (R : Type u_1) (h : CommSemiring.{u_1} R) (dec : α → R) (n : Nat) ↦ ec23517_9587_1_437.{u_1} α R h dec n

@[reducible] noncomputable def ec23517_9587_1_460.{u_1} :
    (R : Type u_1) → (h : CommSemiring.{u_1} R) → (n : Nat) → @MvPolynomial.{0, u_1} (Fin n) R h → Fin n → @MvPolynomial.{0, u_1} (Fin n) R h :=
  fun (R : Type u_1) (h : CommSemiring.{u_1} R) (n : Nat) (p : @MvPolynomial.{0, u_1} (Fin n) R h) (i : Fin n) ↦ ec23517_9587_1_439.{u_1} R h n p i

@[reducible] noncomputable def ec23517_9587_1_461.{u_1} :
    (α : Type) → (R : Type u_1) → (h : CommSemiring.{u_1} R) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → (α → R) → (α → Prop) → (n : Nat) → @MvPolynomial.{0, u_1} (Fin n) R h → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type) (R : Type u_1) (h : CommSemiring.{u_1} R) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) (dec : α → R) (good : α → Prop) (n : Nat) (p : @MvPolynomial.{0, u_1} (Fin n) R h) ↦ ec23517_9587_1_438.{u_1} α R h h_1 dec good n p

@[reducible] noncomputable def ec23517_9587_1_462.{u_1} :
    (α : Type) → (R : Type u_1) → (h : CommSemiring.{u_1} R) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → (α → R) → (α → Prop) → (n : Nat) → @MvPolynomial.{0, u_1} (Fin n) R h → Fin n → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type) (R : Type u_1) (h : CommSemiring.{u_1} R) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) (dec : α → R) (good : α → Prop) (n : Nat) (p : @MvPolynomial.{0, u_1} (Fin n) R h) (i : Fin n) ↦ ec23517_9587_1_442.{u_1} α R h h_1 dec good n p i

@[reducible] noncomputable def ec23517_9587_1_463 :
    (α : Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → ec23517_9587_1_9 α → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) ↦ ec23517_9587_1_443 α h

@[reducible] noncomputable def ec23517_9587_1_464 :
    (n : Nat) → Fin n → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (n : Nat) (i : Fin n) ↦ ec23517_9587_1_448 n i

@[reducible] noncomputable def ec23517_9587_1_465 :
    (α : Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (Prod.{0, 0} (List.{0} Nat) α) :=
  fun (α : Type) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) ↦ ec23517_9587_1_446 α h

@[reducible] noncomputable def ec23517_9587_1_466 :
    (n : Nat) → Fin n → List.{0} Nat → List.{0} Nat :=
  fun (n : Nat) (i : Fin n) ↦ ec23517_9587_1_450 n i

@[reducible] noncomputable def ec23517_9587_1_467 :
    (α : Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → OAI.NumberTheory.Transcendence.Effective.PolyCode α → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) ↦ ec23517_9587_1_449 α h

@[reducible] noncomputable def ec23517_9587_1_468 :
    (α : Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → List.{0} (ec23517_9587_1_9 α) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) ↦ ec23517_9587_1_445 α h

@[reducible] noncomputable def ec23517_9587_1_469 :
    (n : Nat) → Fin n → Nat :=
  fun (n : Nat) (i : Fin n) ↦ ec23517_9587_1_447 n i

@[reducible] noncomputable def ec23517_9587_1_470 :
    (n : Nat) → Fin n → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (n : Nat) (i : Fin n) ↦ ec23517_9587_1_444 n i

@[reducible] noncomputable def ec23517_9587_1_471.{u_1} :
    (R : Type u_1) → (h : CommSemiring.{u_1} R) → (n : Nat) → @MvPolynomial.{0, u_1} (Fin n) R h → @MvPolynomial.{0, u_1} (Fin n) R h → Prop :=
  fun (R : Type u_1) (h : CommSemiring.{u_1} R) (n : Nat) ↦ ec23517_9587_1_454.{u_1} R h n

@[reducible] noncomputable def ec23517_9587_1_472 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec23517_9587_1_451 token token_1 token_2

@[reducible] noncomputable def ec23517_9587_1_473 :
    (α : Type) → (n : Nat) → Fin n → List.{0} (ec23517_9587_1_9 α) → List.{0} (ec23517_9587_1_9 α) :=
  fun (α : Type) (n : Nat) (i : Fin n) ↦ ec23517_9587_1_452 α n i

@[reducible] noncomputable def ec23517_9587_1_474 :
    (α : Type) → (n : Nat) → Fin n → ec23517_9587_1_9 α → Prod.{0, 0} (List.{0} Nat) α :=
  fun (α : Type) (n : Nat) (i : Fin n) ↦ ec23517_9587_1_453 α n i

@[reducible] noncomputable def ec23517_9587_1_476.{u_1} :
    (R : Type u_1) → (h : CommSemiring.{u_1} R) → (n : Nat) → @MvPolynomial.{0, u_1} (Fin n) R h → @MvPolynomial.{0, u_1} (Fin n) R h → @MvPolynomial.{0, u_1} (Fin n) R h :=
  fun (R : Type u_1) (h : CommSemiring.{u_1} R) (n : Nat) ↦ ec23517_9587_1_455.{u_1} R h n

@[reducible] noncomputable def ec23517_9587_1_477.{u_1} :
    (R : Type u_1) → (h : CommSemiring.{u_1} R) → (n : Nat) → Fin n → @MvPolynomial.{0, u_1} (Fin n) R h :=
  fun (R : Type u_1) (h : CommSemiring.{u_1} R) (n : Nat) (i : Fin n) ↦ ec23517_9587_1_458.{u_1} R h n i

@[reducible] noncomputable def ec23517_9587_1_478 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec23517_9587_1_457 token token_1 token_2 token_3

@[reducible] noncomputable def ec23517_9587_1_480 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ OAI.NumberTheory.Transcendence.Effective.envMore (ec23517_9587_1_478 token token_1 token_2 token_3)

@[reducible] noncomputable def ec23517_9587_1_481 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EProg → OAI.NumberTheory.Transcendence.Effective.ETask → Prop :=
  fun (token token_1 token_2 token_3 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ OAI.NumberTheory.Transcendence.Effective.Runs (ec23517_9587_1_478 token token_1 token_2 token_3)

@[reducible] noncomputable def ec23517_9587_1_483.{u_1} :
    (R : Type u_1) → (h : CommSemiring.{u_1} R) → (n : Nat) → @MvPolynomial.{0, u_1} (Fin n) R h → Fin n → @MvPolynomial.{0, u_1} (Fin n) R h :=
  fun (R : Type u_1) (h : CommSemiring.{u_1} R) (n : Nat) (p : @MvPolynomial.{0, u_1} (Fin n) R h) (i : Fin n) ↦ ec23517_9587_1_460.{u_1} R h n p i

@[reducible] noncomputable def ec23517_9587_1_485.{u_1} :
    (α : Type) → (R : Type u_1) → (h : CommSemiring.{u_1} R) → (α → R) → (n : Nat) → OAI.NumberTheory.Transcendence.Effective.PolyCode α → @MvPolynomial.{0, u_1} (Fin n) R h :=
  fun (α : Type) (R : Type u_1) (h : CommSemiring.{u_1} R) (dec : α → R) (n : Nat) ↦ ec23517_9587_1_459.{u_1} α R h dec n

@[reducible] noncomputable def ec23517_9587_1_489.{u_1} :
    (α : Type) → (R : Type u_1) → (h : CommSemiring.{u_1} R) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → (α → R) → (α → Prop) → (n : Nat) → @MvPolynomial.{0, u_1} (Fin n) R h → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type) (R : Type u_1) (h : CommSemiring.{u_1} R) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) (dec : α → R) (good : α → Prop) (n : Nat) (p : @MvPolynomial.{0, u_1} (Fin n) R h) ↦ ec23517_9587_1_461.{u_1} α R h h_1 dec good n p

@[reducible] noncomputable def ec23517_9587_1_490.{u_1} :
    (α : Type) → (R : Type u_1) → (h : CommSemiring.{u_1} R) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → (α → R) → (α → Prop) → (n : Nat) → @MvPolynomial.{0, u_1} (Fin n) R h → Fin n → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type) (R : Type u_1) (h : CommSemiring.{u_1} R) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) (dec : α → R) (good : α → Prop) (n : Nat) (p : @MvPolynomial.{0, u_1} (Fin n) R h) (i : Fin n) ↦ ec23517_9587_1_462.{u_1} α R h h_1 dec good n p i

@[reducible] noncomputable def ec23517_9587_1_491 :
    (n : Nat) → Fin n → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (n : Nat) (i : Fin n) ↦ ec23517_9587_1_470 n i

@[reducible] noncomputable def ec23517_9587_1_492 :
    (n : Nat) → Fin n → List.{0} Nat → List.{0} Nat :=
  fun (n : Nat) (i : Fin n) ↦ ec23517_9587_1_466 n i

@[reducible] noncomputable def ec23517_9587_1_493 :
    (α : Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → ec23517_9587_1_9 α → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) ↦ ec23517_9587_1_463 α h

@[reducible] noncomputable def ec23517_9587_1_494 :
    (α : Type) → OAI.NumberTheory.Transcendence.Effective.PolyCode α → ec23517_9587_1_9 α → Prop :=
  fun (α : Type) (l : OAI.NumberTheory.Transcendence.Effective.PolyCode α) ↦ ec23517_9587_1_101 α l

@[reducible] noncomputable def ec23517_9587_1_495 :
    (α : Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → List.{0} (ec23517_9587_1_9 α) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) ↦ ec23517_9587_1_468 α h

end OAI.NumberTheory.Transcendence.Effective
end
end
end


