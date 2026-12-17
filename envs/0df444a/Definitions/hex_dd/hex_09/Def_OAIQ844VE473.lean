-- Prove2me | Definitions.hex_dd.hex_09.Def_OAIQ844VE473
-- name    : OAIQ844VE473
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-17T01:27:56.447338+00:00
-- url     : https://prove2.me/theorems/dd09d572-a664-543a-8f1e-fd361cb01be3
-- title:
--   Definitions bundle OAIQ844VE473 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 355 declarations of OpenAI's Lean: 232 definitions and 123 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_1308`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_1313`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_1328`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_1329`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_1348`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_1357`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_1364`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_1373`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_1379`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_1384`, `OAI.NumberTheory.EffectiveVojta.Jacobian.ec30303_784_1_100`, `OAI.NumberTheory.EffectiveVojta.Jacobian.ec30303_784_1_101`, `OAI.NumberTheory.EffectiveVojta.Jacobian.ec30303_784_1_102`, `OAI.NumberTheory.EffectiveVojta.Jacobian.ec30303_784_1_103`, `OAI.NumberTheory.EffectiveVojta.Jacobian.ec30303_784_1_104`, `OAI.NumberTheory.EffectiveVojta.Jacobian.ec30303_784_1_105`, `OAI.NumberTheory.EffectiveVojta.Jacobian.ec30303_784_1_107`, `OAI.NumberTheory.EffectiveVojta.Jacobian.ec30303_784_1_108`, `OAI.NumberTheory.EffectiveVojta.Jacobian.ec30303_784_1_110`, `OAI.NumberTheory.EffectiveVojta.Jacobian.ec30303_784_1_111`, `OAI.NumberTheory.EffectiveVojta.Jacobian.ec30303_784_1_113`, `OAI.NumberTheory.EffectiveVojta.Jacobian.ec30303_784_1_117`, `OAI.NumberTheory.EffectiveVojta.Jacobian.ec30303_784_1_118`, `OAI.NumberTheory.EffectiveVojta.Jacobian.ec30303_784_1_121`, `OAI.NumberTheory.EffectiveVojta.Jacobian.ec30303_784_1_122`, `OAI.NumberTheory.EffectiveVojta.Jacobian.ec30303_784_1_123`, `OAI.NumberTheory.EffectiveVojta.Jacobian.ec30303_784_1_124`, `OAI.NumberTheory.EffectiveVojta.Jacobian.ec30303_784_1_125`, `OAI.NumberTheory.EffectiveVojta.Jacobian.ec30303_784_1_126`, `OAI.NumberTheory.EffectiveVojta.Jacobian.ec30303_784_1_127`, `OAI.NumberTheory.EffectiveVojta.Jacobian.ec30303_784_1_128`, `OAI.NumberTheory.EffectiveVojta.Jacobian.ec30303_784_1_130`, `OAI.NumberTheory.EffectiveVojta.Jacobian.ec30303_784_1_131`, `OAI.NumberTheory.EffectiveVojta.Jacobian.ec30303_784_1_133`, `OAI.NumberTheory.EffectiveVojta.Jacobian.ec30303_784_1_135`, `OAI.NumberTheory.EffectiveVojta.Jacobian.ec30303_784_1_136`, `OAI.NumberTheory.EffectiveVojta.Jacobian.ec30303_784_1_137`, `OAI.NumberTheory.EffectiveVojta.Jacobian.ec30303_784_1_138`, `OAI.NumberTheory.EffectiveVojta.Jacobian.ec30303_784_1_139`, `OAI.NumberTheory.EffectiveVojta.Jacobian.ec30303_784_1_141` and 192 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_GluingCorrection`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/GluingCorrection.lean), [`EffectiveVojta_Jacobian_ShortRows`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ShortRows.lean), [`EffectiveVojta_Jacobian_SingleTargetGluing`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/SingleTargetGluing.lean), [`EffectiveVojta_Obstruction_HermiteCost`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/HermiteCost.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE460`, `OAIQ844VE461`, `OAIQ844VE462`, `OAIQ844VE463`, `OAIQ844VE464` and `OAIQ844VE465` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE479`, `OAIQ844VE480`, `OAIQ844VE481` and `OAIQ844VE482`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.ForwardDiff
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
import Mathlib.Analysis.Complex.Exponential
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
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Sym.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.FieldTheory.Perfect
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.Trace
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
import Mathlib.Order.Filter.AtTopBot.Basic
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
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.MvPolynomial.Expand
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.WittVector.Identities
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.GCongr
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_71.hex_2f.Def_OAIQ844VE460
import Definitions.hex_80.hex_c8.Def_OAIQ844VE461
import Definitions.hex_fa.hex_45.Def_OAIQ844VE462
import Definitions.hex_8d.hex_ef.Def_OAIQ844VE463
import Definitions.hex_22.hex_c9.Def_OAIQ844VE464
import Definitions.hex_7b.hex_b0.Def_OAIQ844VE465

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_GluingCorrection
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instIsOrderedAddMonoid _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instLattice _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderZ _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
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

local notation "S" => WP a.Axis a.s (ZMod p)

/-! ## Digit substitution -/

/-! ## Degree and energy bounds -/

variable (g : Scale B K H)
include g

/-! ## Single correction -/

/-! ## Correcting -/

omit g [Fact p.Prime] in
theorem ec73929_6895_1_1939 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (x₀ : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int), @Eq.{1} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.decode B K H a x₀) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.z₀ B K H a) → @Ne.{1} (ZMod p) (@Int.cast.{0} (ZMod p) (@AddGroupWithOne.toIntCast.{0} (ZMod p) (@Ring.toAddGroupWithOne.{0} (ZMod p) (@DivisionRing.toRing.{0} (ZMod p) (@Field.toDivisionRing.{0} (ZMod p) (@ZMod.instField p ec_h0))))) (x₀ (@Option.none.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))))) (@OfNat.ofNat.{0} (ZMod p) (nat_lit 0) (@Zero.toOfNat0.{0} (ZMod p) (@MulZeroClass.toZero.{0} (ZMod p) (@instMulZeroClassOfSemiring.{0} (ZMod p) (@CommSemiring.toSemiring.{0} (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))))))) → ∀ (F : Finset.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int)) (I : Type) (fin : Fintype.{0} I) (V : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0)) (W' : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0)) (M : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)), (@Exists.{1} (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) fun (Y : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) ↦ @Exists.{1} (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) fun (Z : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) ↦ And (@OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_529 B K H a))) (ZMod p) (ec73929_6895_1_517 p ec_h0) (@ec73929_6895_1_533 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_551 B K H a p)) V) (And (@OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_529 B K H a))) (ZMod p) (ec73929_6895_1_517 p ec_h0) (@ec73929_6895_1_533 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_551 B K H a p)) W') (And (∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_529 B K H a))) (ZMod p) (ec73929_6895_1_517 p ec_h0) (@ec73929_6895_1_533 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_551 B K H a p)) (M i)) (And (∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_529 B K H a))) (ZMod p) (ec73929_6895_1_517 p ec_h0) (@ec73929_6895_1_533 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_551 B K H a p)) (Y i)) (And (∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_529 B K H a))) (ZMod p) (ec73929_6895_1_517 p ec_h0) (@ec73929_6895_1_533 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_551 B K H a p)) (Z i)) (And (@OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_529 B K H a))) (ZMod p) (ec73929_6895_1_517 p ec_h0) (@OAI.NumberTheory.ABC.Witt.scaledWt.{0} (ec73929_6895_1_529 B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p (ec73929_6895_1_531 B K H a)) (ec73929_6895_1_49 (ec73929_6895_1_534 B K H a) (ec73929_6895_1_551 B K H a p)) V) (And (∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_529 B K H a))) (ZMod p) (ec73929_6895_1_517 p ec_h0) (@OAI.NumberTheory.ABC.Witt.scaledWt.{0} (ec73929_6895_1_529 B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p (ec73929_6895_1_531 B K H a)) (ec73929_6895_1_49 (ec73929_6895_1_50 (ec73929_6895_1_531 B K H a (ec73929_6895_1_63 B K H a)) (ec73929_6895_1_83 B)) (ec73929_6895_1_551 B K H a p)) (Y i)) (And (@Ne.{1} (ZMod p) (ec73929_6895_1_602 B K H a p ec_h0 V) (ec73929_6895_1_525 p ec_h0)) (∀ (z : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int), @Membership.mem.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int) (Finset.{0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int)) (@SetLike.instMembership.{0, 0} (Finset.{0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int)) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int) (@Finset.instSetLike.{0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int))) (ec73929_6895_1_174 B K H a F) z → And (@OAI.NumberTheory.ABC.Witt.Jet.{0, 0} p (ec73929_6895_1_529 B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ZMod p) (ZMod.commRing p) ec_h0 (ec73929_6895_1_577 B K H a p ec_h0 z) (ec73929_6895_1_546 B K H a p) V (ec73929_6895_1_613 B K H a p ec_h0 W' (ec73929_6895_1_610 B K H a p ec_h0 I fin fun (i : I) ↦ ec73929_6895_1_558 B K H a p ec_h0 (M i) (Y i)))) (∀ (i : I), @OAI.NumberTheory.ABC.Witt.Jet.{0, 0} p (ec73929_6895_1_529 B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ZMod p) (ZMod.commRing p) ec_h0 (ec73929_6895_1_577 B K H a p ec_h0 z) (ec73929_6895_1_546 B K H a p) (Y i) (ec73929_6895_1_559 B K H a p ec_h0 (Z i)))))))))))) → @Exists.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_1937 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) fun (f : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_1937 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) ↦ @Exists.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_1938 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) fun (u : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_1938 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) ↦ @OAI.NumberTheory.EffectiveVojta.Obstruction.HasAgreement (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_1938 B K H a) p (ec73929_6895_1_32 B K H a) ec_h0 (ec73929_6895_1_86 B) (ec73929_6895_1_46 B K H a) K (ec73929_6895_1_632 B K H a) x₀ F f u :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (x₀ : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) (hx : @Eq.{1} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.decode B K H a x₀) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.z₀ B K H a)) (ne : @Ne.{1} (ZMod p) (@Int.cast.{0} (ZMod p) (@AddGroupWithOne.toIntCast.{0} (ZMod p) (@Ring.toAddGroupWithOne.{0} (ZMod p) (@DivisionRing.toRing.{0} (ZMod p) (@Field.toDivisionRing.{0} (ZMod p) (@ZMod.instField p ec_h0))))) (x₀ (@Option.none.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))))) (@OfNat.ofNat.{0} (ZMod p) (nat_lit 0) (@Zero.toOfNat0.{0} (ZMod p) (@MulZeroClass.toZero.{0} (ZMod p) (@instMulZeroClassOfSemiring.{0} (ZMod p) (@CommSemiring.toSemiring.{0} (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0))))))))) (F : Finset.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int)) (I : Type) (fin : Fintype.{0} I) (V : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0)) (W' : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0)) (M : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) (h : @Exists.{1} (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) fun (Y : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) ↦ @Exists.{1} (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) fun (Z : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) ↦ And (@OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_529 B K H a))) (ZMod p) (ec73929_6895_1_517 p ec_h0) (@ec73929_6895_1_533 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_551 B K H a p)) V) (And (@OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_529 B K H a))) (ZMod p) (ec73929_6895_1_517 p ec_h0) (@ec73929_6895_1_533 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_551 B K H a p)) W') (And (∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_529 B K H a))) (ZMod p) (ec73929_6895_1_517 p ec_h0) (@ec73929_6895_1_533 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_551 B K H a p)) (M i)) (And (∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_529 B K H a))) (ZMod p) (ec73929_6895_1_517 p ec_h0) (@ec73929_6895_1_533 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_551 B K H a p)) (Y i)) (And (∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_529 B K H a))) (ZMod p) (ec73929_6895_1_517 p ec_h0) (@ec73929_6895_1_533 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_551 B K H a p)) (Z i)) (And (@OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_529 B K H a))) (ZMod p) (ec73929_6895_1_517 p ec_h0) (@OAI.NumberTheory.ABC.Witt.scaledWt.{0} (ec73929_6895_1_529 B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p (ec73929_6895_1_531 B K H a)) (ec73929_6895_1_49 (ec73929_6895_1_534 B K H a) (ec73929_6895_1_551 B K H a p)) V) (And (∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_529 B K H a))) (ZMod p) (ec73929_6895_1_517 p ec_h0) (@OAI.NumberTheory.ABC.Witt.scaledWt.{0} (ec73929_6895_1_529 B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p (ec73929_6895_1_531 B K H a)) (ec73929_6895_1_49 (ec73929_6895_1_50 (ec73929_6895_1_531 B K H a (ec73929_6895_1_63 B K H a)) (ec73929_6895_1_83 B)) (ec73929_6895_1_551 B K H a p)) (Y i)) (And (@Ne.{1} (ZMod p) (ec73929_6895_1_602 B K H a p ec_h0 V) (ec73929_6895_1_525 p ec_h0)) (∀ (z : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int), @Membership.mem.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int) (Finset.{0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int)) (@SetLike.instMembership.{0, 0} (Finset.{0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int)) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int) (@Finset.instSetLike.{0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int))) (ec73929_6895_1_174 B K H a F) z → And (@OAI.NumberTheory.ABC.Witt.Jet.{0, 0} p (ec73929_6895_1_529 B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ZMod p) (ZMod.commRing p) ec_h0 (ec73929_6895_1_577 B K H a p ec_h0 z) (ec73929_6895_1_546 B K H a p) V (ec73929_6895_1_613 B K H a p ec_h0 W' (ec73929_6895_1_610 B K H a p ec_h0 I fin fun (i : I) ↦ ec73929_6895_1_558 B K H a p ec_h0 (M i) (Y i)))) (∀ (i : I), @OAI.NumberTheory.ABC.Witt.Jet.{0, 0} p (ec73929_6895_1_529 B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ZMod p) (ZMod.commRing p) ec_h0 (ec73929_6895_1_577 B K H a p ec_h0 z) (ec73929_6895_1_546 B K H a p) (Y i) (ec73929_6895_1_559 B K H a p ec_h0 (Z i)))))))))))) ↦ @ec73929_6895_1_701 B K H a p ec_h0 I (fun (Y : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) ↦ @Exists.{1} (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_1928 B K H a) (ZMod p) (ec73929_6895_1_1926 p ec_h0)) fun (Z : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_1928 B K H a) (ZMod p) (ec73929_6895_1_1926 p ec_h0)) ↦ And (@OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1932 B K H a))) (ZMod p) (ec73929_6895_1_1926 p ec_h0) (@ec73929_6895_1_633 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_1935 B K H a p)) V) (And (@OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1932 B K H a))) (ZMod p) (ec73929_6895_1_1926 p ec_h0) (@ec73929_6895_1_633 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_1935 B K H a p)) W') (And (∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1932 B K H a))) (ZMod p) (ec73929_6895_1_1926 p ec_h0) (@ec73929_6895_1_633 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_1935 B K H a p)) (M i)) (And (∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1932 B K H a))) (ZMod p) (ec73929_6895_1_1926 p ec_h0) (@ec73929_6895_1_633 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_1935 B K H a p)) (Y i)) (And (∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1932 B K H a))) (ZMod p) (ec73929_6895_1_1926 p ec_h0) (@ec73929_6895_1_633 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_1935 B K H a p)) (Z i)) (And (@OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1932 B K H a))) (ZMod p) (ec73929_6895_1_1926 p ec_h0) (@OAI.NumberTheory.ABC.Witt.scaledWt.{0} (ec73929_6895_1_1932 B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p (ec73929_6895_1_1933 B K H a)) (ec73929_6895_1_49 (ec73929_6895_1_639 B K H a) (ec73929_6895_1_1935 B K H a p)) V) (And (∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1932 B K H a))) (ZMod p) (ec73929_6895_1_1926 p ec_h0) (@OAI.NumberTheory.ABC.Witt.scaledWt.{0} (ec73929_6895_1_1932 B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p (ec73929_6895_1_1933 B K H a)) (ec73929_6895_1_49 (ec73929_6895_1_50 (ec73929_6895_1_1933 B K H a (ec73929_6895_1_63 B K H a)) (ec73929_6895_1_83 B)) (ec73929_6895_1_1935 B K H a p)) (Y i)) (And (@Ne.{1} (ZMod p) (ec73929_6895_1_707 B K H a p ec_h0 V) (ec73929_6895_1_618 p ec_h0)) (∀ (z : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int), @Membership.mem.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int) (Finset.{0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int)) (@SetLike.instMembership.{0, 0} (Finset.{0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int)) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int) (@Finset.instSetLike.{0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int))) (ec73929_6895_1_174 B K H a F) z → And (@OAI.NumberTheory.ABC.Witt.Jet.{0, 0} p (ec73929_6895_1_1932 B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ZMod p) (ZMod.commRing p) ec_h0 (ec73929_6895_1_1936 B K H a p ec_h0 z) (ec73929_6895_1_1934 B K H a p) V (ec73929_6895_1_697 B K H a p ec_h0 W' (ec73929_6895_1_717 B K H a p ec_h0 I fin fun (i : I) ↦ ec73929_6895_1_684 B K H a p ec_h0 (M i) (Y i)))) (∀ (i : I), @OAI.NumberTheory.ABC.Witt.Jet.{0, 0} p (ec73929_6895_1_1932 B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ZMod p) (ZMod.commRing p) ec_h0 (ec73929_6895_1_1936 B K H a p ec_h0 z) (ec73929_6895_1_1934 B K H a p) (Y i) (ec73929_6895_1_692 B K H a p ec_h0 (Z i)))))))))))) (fun (x : @Exists.{1} (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) fun (Y : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) ↦ @Exists.{1} (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) fun (Z : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) ↦ And (@OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_637 B K H a))) (ZMod p) (ec73929_6895_1_620 p ec_h0) (@ec73929_6895_1_633 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_649 B K H a p)) V) (And (@OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_637 B K H a))) (ZMod p) (ec73929_6895_1_620 p ec_h0) (@ec73929_6895_1_633 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_649 B K H a p)) W') (And (∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_637 B K H a))) (ZMod p) (ec73929_6895_1_620 p ec_h0) (@ec73929_6895_1_633 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_649 B K H a p)) (M i)) (And (∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_637 B K H a))) (ZMod p) (ec73929_6895_1_620 p ec_h0) (@ec73929_6895_1_633 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_649 B K H a p)) (Y i)) (And (∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_637 B K H a))) (ZMod p) (ec73929_6895_1_620 p ec_h0) (@ec73929_6895_1_633 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_649 B K H a p)) (Z i)) (And (@OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_637 B K H a))) (ZMod p) (ec73929_6895_1_620 p ec_h0) (@OAI.NumberTheory.ABC.Witt.scaledWt.{0} (ec73929_6895_1_637 B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p (ec73929_6895_1_638 B K H a)) (ec73929_6895_1_49 (ec73929_6895_1_639 B K H a) (ec73929_6895_1_649 B K H a p)) V) (And (∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_637 B K H a))) (ZMod p) (ec73929_6895_1_620 p ec_h0) (@OAI.NumberTheory.ABC.Witt.scaledWt.{0} (ec73929_6895_1_637 B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p (ec73929_6895_1_638 B K H a)) (ec73929_6895_1_49 (ec73929_6895_1_50 (ec73929_6895_1_638 B K H a (ec73929_6895_1_63 B K H a)) (ec73929_6895_1_83 B)) (ec73929_6895_1_649 B K H a p)) (Y i)) (And (@Ne.{1} (ZMod p) (ec73929_6895_1_707 B K H a p ec_h0 V) (ec73929_6895_1_618 p ec_h0)) (∀ (z : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int), @Membership.mem.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int) (Finset.{0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int)) (@SetLike.instMembership.{0, 0} (Finset.{0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int)) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int) (@Finset.instSetLike.{0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int))) (ec73929_6895_1_174 B K H a F) z → And (@OAI.NumberTheory.ABC.Witt.Jet.{0, 0} p (ec73929_6895_1_637 B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ZMod p) (ZMod.commRing p) ec_h0 (ec73929_6895_1_676 B K H a p ec_h0 z) (ec73929_6895_1_653 B K H a p) V (ec73929_6895_1_697 B K H a p ec_h0 W' (ec73929_6895_1_717 B K H a p ec_h0 I fin fun (i : I) ↦ ec73929_6895_1_684 B K H a p ec_h0 (M i) (Y i)))) (∀ (i : I), @OAI.NumberTheory.ABC.Witt.Jet.{0, 0} p (ec73929_6895_1_637 B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ZMod p) (ZMod.commRing p) ec_h0 (ec73929_6895_1_676 B K H a p ec_h0 z) (ec73929_6895_1_653 B K H a p) (Y i) (ec73929_6895_1_692 B K H a p ec_h0 (Z i)))))))))))) ↦ @Exists.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_1937 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) fun (f : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_1937 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) ↦ @Exists.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_1938 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) fun (u : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_1938 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) ↦ @OAI.NumberTheory.EffectiveVojta.Obstruction.HasAgreement (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_1938 B K H a) p (ec73929_6895_1_32 B K H a) ec_h0 (ec73929_6895_1_86 B) (ec73929_6895_1_46 B K H a) K (ec73929_6895_1_632 B K H a) x₀ F f u) h (ec73929_6895_1_1925 B K H a p ec_h0 g x₀ hx ne F I fin V W' M)

omit g [Fact p.Prime] in
theorem ec73929_6895_1_1959 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (x₀ : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int), @Eq.{1} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.decode B K H a x₀) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.z₀ B K H a) → @Ne.{1} (ZMod p) (@Int.cast.{0} (ZMod p) (@AddGroupWithOne.toIntCast.{0} (ZMod p) (@Ring.toAddGroupWithOne.{0} (ZMod p) (@DivisionRing.toRing.{0} (ZMod p) (@Field.toDivisionRing.{0} (ZMod p) (@ZMod.instField p ec_h0))))) (x₀ (@Option.none.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))))) (@OfNat.ofNat.{0} (ZMod p) (nat_lit 0) (@Zero.toOfNat0.{0} (ZMod p) (@MulZeroClass.toZero.{0} (ZMod p) (@instMulZeroClassOfSemiring.{0} (ZMod p) (@CommSemiring.toSemiring.{0} (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))))))) → ∀ (F : Finset.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int)) (I : Type) (fin : Fintype.{0} I) (V : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0)) (W' : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0)), (@Exists.{1} (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0)) fun (M : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0)) ↦ @Exists.{1} (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0)) fun (Y : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0)) ↦ @Exists.{1} (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0)) fun (Z : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0)) ↦ And (@OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_437 B K H a))) (ZMod p) (ec73929_6895_1_425 p ec_h0) (@ec73929_6895_1_436 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_448 B K H a p)) V) (And (@OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_437 B K H a))) (ZMod p) (ec73929_6895_1_425 p ec_h0) (@ec73929_6895_1_436 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_448 B K H a p)) W') (And (∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_437 B K H a))) (ZMod p) (ec73929_6895_1_425 p ec_h0) (@ec73929_6895_1_436 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_448 B K H a p)) (M i)) (And (∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_437 B K H a))) (ZMod p) (ec73929_6895_1_425 p ec_h0) (@ec73929_6895_1_436 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_448 B K H a p)) (Y i)) (And (∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_437 B K H a))) (ZMod p) (ec73929_6895_1_425 p ec_h0) (@ec73929_6895_1_436 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_448 B K H a p)) (Z i)) (And (@OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_437 B K H a))) (ZMod p) (ec73929_6895_1_425 p ec_h0) (@OAI.NumberTheory.ABC.Witt.scaledWt.{0} (ec73929_6895_1_437 B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p (ec73929_6895_1_432 B K H a)) (ec73929_6895_1_49 (ec73929_6895_1_435 B K H a) (ec73929_6895_1_448 B K H a p)) V) (And (∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_437 B K H a))) (ZMod p) (ec73929_6895_1_425 p ec_h0) (@OAI.NumberTheory.ABC.Witt.scaledWt.{0} (ec73929_6895_1_437 B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p (ec73929_6895_1_432 B K H a)) (ec73929_6895_1_49 (ec73929_6895_1_50 (ec73929_6895_1_432 B K H a (ec73929_6895_1_63 B K H a)) (ec73929_6895_1_83 B)) (ec73929_6895_1_448 B K H a p)) (Y i)) (And (@Ne.{1} (ZMod p) (ec73929_6895_1_504 B K H a p ec_h0 V) (ec73929_6895_1_428 p ec_h0)) (∀ (z : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int), @Membership.mem.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int) (Finset.{0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int)) (@SetLike.instMembership.{0, 0} (Finset.{0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int)) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int) (@Finset.instSetLike.{0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int))) (ec73929_6895_1_174 B K H a F) z → And (@OAI.NumberTheory.ABC.Witt.Jet.{0, 0} p (ec73929_6895_1_437 B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ZMod p) (ZMod.commRing p) ec_h0 (ec73929_6895_1_478 B K H a p ec_h0 z) (ec73929_6895_1_444 B K H a p) V (ec73929_6895_1_479 B K H a p ec_h0 (ec73929_6895_1_472 B K H a p ec_h0 W') (ec73929_6895_1_508 B K H a p ec_h0 I fin fun (i : I) ↦ ec73929_6895_1_490 B K H a p ec_h0 (M i) (Y i)))) (∀ (i : I), @OAI.NumberTheory.ABC.Witt.Jet.{0, 0} p (ec73929_6895_1_437 B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ZMod p) (ZMod.commRing p) ec_h0 (ec73929_6895_1_478 B K H a p ec_h0 z) (ec73929_6895_1_444 B K H a p) (Y i) (ec73929_6895_1_471 B K H a p ec_h0 (Z i)))))))))))) → @Exists.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_1957 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) fun (f : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_1957 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) ↦ @Exists.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_1958 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) fun (u : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_1958 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) ↦ @OAI.NumberTheory.EffectiveVojta.Obstruction.HasAgreement (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_1958 B K H a) p (ec73929_6895_1_32 B K H a) ec_h0 (ec73929_6895_1_86 B) (ec73929_6895_1_46 B K H a) K (ec73929_6895_1_532 B K H a) x₀ F f u :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (x₀ : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) (hx : @Eq.{1} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.decode B K H a x₀) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.z₀ B K H a)) (ne : @Ne.{1} (ZMod p) (@Int.cast.{0} (ZMod p) (@AddGroupWithOne.toIntCast.{0} (ZMod p) (@Ring.toAddGroupWithOne.{0} (ZMod p) (@DivisionRing.toRing.{0} (ZMod p) (@Field.toDivisionRing.{0} (ZMod p) (@ZMod.instField p ec_h0))))) (x₀ (@Option.none.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))))) (@OfNat.ofNat.{0} (ZMod p) (nat_lit 0) (@Zero.toOfNat0.{0} (ZMod p) (@MulZeroClass.toZero.{0} (ZMod p) (@instMulZeroClassOfSemiring.{0} (ZMod p) (@CommSemiring.toSemiring.{0} (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0))))))))) (F : Finset.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int)) (I : Type) (fin : Fintype.{0} I) (V : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0}
    (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0)) (W' : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0)) (h : @Exists.{1} (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0)) fun (M : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0)) ↦ @Exists.{1} (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0)) fun (Y : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0)) ↦ @Exists.{1} (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0)) fun (Z : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a)
    (ZMod p) (ec73929_6895_1_425 p ec_h0)) ↦ And (@OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_437 B K H a))) (ZMod p) (ec73929_6895_1_425 p ec_h0) (@ec73929_6895_1_436 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_448 B K H a p)) V) (And (@OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_437 B K H a))) (ZMod p) (ec73929_6895_1_425 p ec_h0) (@ec73929_6895_1_436 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_448 B K H a p)) W') (And (∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_437 B K H a))) (ZMod p) (ec73929_6895_1_425 p ec_h0) (@ec73929_6895_1_436 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_448 B K H a p)) (M i)) (And (∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_437 B K H a))) (ZMod p) (ec73929_6895_1_425 p ec_h0) (@ec73929_6895_1_436 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p)
    (ec73929_6895_1_49 B (ec73929_6895_1_448 B K H a p)) (Y i)) (And (∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_437 B K H a))) (ZMod p) (ec73929_6895_1_425 p ec_h0) (@ec73929_6895_1_436 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_448 B K H a p)) (Z i)) (And (@OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_437 B K H a))) (ZMod p) (ec73929_6895_1_425 p ec_h0) (@OAI.NumberTheory.ABC.Witt.scaledWt.{0} (ec73929_6895_1_437 B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p (ec73929_6895_1_432 B K H a)) (ec73929_6895_1_49 (ec73929_6895_1_435 B K H a) (ec73929_6895_1_448 B K H a p)) V) (And (∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_437 B K H a))) (ZMod p) (ec73929_6895_1_425 p ec_h0) (@OAI.NumberTheory.ABC.Witt.scaledWt.{0} (ec73929_6895_1_437 B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p (ec73929_6895_1_432 B K H a)) (ec73929_6895_1_49 (ec73929_6895_1_50 (ec73929_6895_1_432 B K H a (ec73929_6895_1_63 B K H a)) (ec73929_6895_1_83 B)) (ec73929_6895_1_448 B K H a p))
    (Y i)) (And (@Ne.{1} (ZMod p) (ec73929_6895_1_504 B K H a p ec_h0 V) (ec73929_6895_1_428 p ec_h0)) (∀ (z : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int), @Membership.mem.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int) (Finset.{0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int)) (@SetLike.instMembership.{0, 0} (Finset.{0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int)) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int) (@Finset.instSetLike.{0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int))) (ec73929_6895_1_174 B K H a F) z → And (@OAI.NumberTheory.ABC.Witt.Jet.{0, 0} p (ec73929_6895_1_437 B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ZMod p) (ZMod.commRing p) ec_h0 (ec73929_6895_1_478 B K H a p ec_h0 z) (ec73929_6895_1_444 B K H a p) V (ec73929_6895_1_479 B K H a p ec_h0 (ec73929_6895_1_472 B K H a p ec_h0 W') (ec73929_6895_1_508 B K H a p ec_h0 I fin fun (i : I) ↦ ec73929_6895_1_490 B K H a p ec_h0 (M i) (Y i)))) (∀ (i : I), @OAI.NumberTheory.ABC.Witt.Jet.{0, 0} p (ec73929_6895_1_437 B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ZMod p) (ZMod.commRing p) ec_h0 (ec73929_6895_1_478 B K H a p ec_h0 z) (ec73929_6895_1_444 B K H a p)
    (Y i) (ec73929_6895_1_471 B K H a p ec_h0 (Z i)))))))))))) ↦ @ec73929_6895_1_595 B K H a p ec_h0 I (fun (M : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) ↦ @Exists.{1} (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_1942 B K H a) (ZMod p) (ec73929_6895_1_1940 p ec_h0)) fun (Y : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_1942 B K H a) (ZMod p) (ec73929_6895_1_1940 p ec_h0)) ↦ @Exists.{1} (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_1948 B K H a) (ZMod p) (ec73929_6895_1_1946 p ec_h0)) fun (Z : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_1948 B K H a) (ZMod p) (ec73929_6895_1_1946 p ec_h0)) ↦ And (@OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1952 B K H a))) (ZMod p) (ec73929_6895_1_1946 p ec_h0) (@ec73929_6895_1_533 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_1955 B K H a p)) V)
    (And (@OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1952 B K H a))) (ZMod p) (ec73929_6895_1_1946 p ec_h0) (@ec73929_6895_1_533 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_1955 B K H a p)) W') (And (∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1952 B K H a))) (ZMod p) (ec73929_6895_1_1946 p ec_h0) (@ec73929_6895_1_533 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_1955 B K H a p)) (M i)) (And (∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1952 B K H a))) (ZMod p) (ec73929_6895_1_1946 p ec_h0) (@ec73929_6895_1_533 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_1955 B K H a p)) (Y i)) (And (∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1952 B K H a))) (ZMod p) (ec73929_6895_1_1946 p ec_h0) (@ec73929_6895_1_533 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p)
    (ec73929_6895_1_49 B (ec73929_6895_1_1955 B K H a p)) (Z i)) (And (@OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1952 B K H a))) (ZMod p) (ec73929_6895_1_1946 p ec_h0) (@OAI.NumberTheory.ABC.Witt.scaledWt.{0} (ec73929_6895_1_1952 B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p (ec73929_6895_1_1953 B K H a)) (ec73929_6895_1_49 (ec73929_6895_1_534 B K H a) (ec73929_6895_1_1955 B K H a p)) V) (And (∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1952 B K H a))) (ZMod p) (ec73929_6895_1_1946 p ec_h0) (@OAI.NumberTheory.ABC.Witt.scaledWt.{0} (ec73929_6895_1_1952 B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p (ec73929_6895_1_1953 B K H a)) (ec73929_6895_1_49 (ec73929_6895_1_50 (ec73929_6895_1_1953 B K H a (ec73929_6895_1_63 B K H a)) (ec73929_6895_1_83 B)) (ec73929_6895_1_1955 B K H a p)) (Y i)) (And (@Ne.{1} (ZMod p) (ec73929_6895_1_602 B K H a p ec_h0 V) (ec73929_6895_1_525 p ec_h0)) (∀ (z : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int), @Membership.mem.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int) (Finset.{0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int))
    (@SetLike.instMembership.{0, 0} (Finset.{0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int)) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int) (@Finset.instSetLike.{0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int))) (ec73929_6895_1_174 B K H a F) z → And (@OAI.NumberTheory.ABC.Witt.Jet.{0, 0} p (ec73929_6895_1_1952 B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ZMod p) (ZMod.commRing p) ec_h0 (ec73929_6895_1_1956 B K H a p ec_h0 z) (ec73929_6895_1_1954 B K H a p) V (ec73929_6895_1_613 B K H a p ec_h0 W' (ec73929_6895_1_610 B K H a p ec_h0 I fin fun (i : I) ↦ ec73929_6895_1_558 B K H a p ec_h0 (M i) (Y i)))) (∀ (i : I), @OAI.NumberTheory.ABC.Witt.Jet.{0, 0} p (ec73929_6895_1_1952 B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ZMod p) (ZMod.commRing p) ec_h0 (ec73929_6895_1_1956 B K H a p ec_h0 z) (ec73929_6895_1_1954 B K H a p) (Y i) (ec73929_6895_1_559 B K H a p ec_h0 (Z i)))))))))))) (fun (x : @Exists.{1} (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) fun (M : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p)
    (ec73929_6895_1_517 p ec_h0)) ↦ @Exists.{1} (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) fun (Y : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) ↦ @Exists.{1} (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) fun (Z : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) ↦ And (@OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_529 B K H a))) (ZMod p) (ec73929_6895_1_517 p ec_h0) (@ec73929_6895_1_533 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_551 B K H a p)) V) (And (@OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_529 B K H a))) (ZMod p) (ec73929_6895_1_517 p ec_h0) (@ec73929_6895_1_533 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p)
    (ec73929_6895_1_49 B (ec73929_6895_1_551 B K H a p)) W') (And (∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_529 B K H a))) (ZMod p) (ec73929_6895_1_517 p ec_h0) (@ec73929_6895_1_533 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_551 B K H a p)) (M i)) (And (∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_529 B K H a))) (ZMod p) (ec73929_6895_1_517 p ec_h0) (@ec73929_6895_1_533 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_551 B K H a p)) (Y i)) (And (∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_529 B K H a))) (ZMod p) (ec73929_6895_1_517 p ec_h0) (@ec73929_6895_1_533 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_551 B K H a p)) (Z i)) (And (@OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_529 B K H a))) (ZMod p) (ec73929_6895_1_517 p ec_h0) (@OAI.NumberTheory.ABC.Witt.scaledWt.{0}
    (ec73929_6895_1_529 B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p (ec73929_6895_1_531 B K H a)) (ec73929_6895_1_49 (ec73929_6895_1_534 B K H a) (ec73929_6895_1_551 B K H a p)) V) (And (∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_529 B K H a))) (ZMod p) (ec73929_6895_1_517 p ec_h0) (@OAI.NumberTheory.ABC.Witt.scaledWt.{0} (ec73929_6895_1_529 B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p (ec73929_6895_1_531 B K H a)) (ec73929_6895_1_49 (ec73929_6895_1_50 (ec73929_6895_1_531 B K H a (ec73929_6895_1_63 B K H a)) (ec73929_6895_1_83 B)) (ec73929_6895_1_551 B K H a p)) (Y i)) (And (@Ne.{1} (ZMod p) (ec73929_6895_1_602 B K H a p ec_h0 V) (ec73929_6895_1_525 p ec_h0)) (∀ (z : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int), @Membership.mem.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int) (Finset.{0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int)) (@SetLike.instMembership.{0, 0} (Finset.{0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int)) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int) (@Finset.instSetLike.{0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int)))
    (ec73929_6895_1_174 B K H a F) z → And (@OAI.NumberTheory.ABC.Witt.Jet.{0, 0} p (ec73929_6895_1_529 B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ZMod p) (ZMod.commRing p) ec_h0 (ec73929_6895_1_577 B K H a p ec_h0 z) (ec73929_6895_1_546 B K H a p) V (ec73929_6895_1_613 B K H a p ec_h0 W' (ec73929_6895_1_610 B K H a p ec_h0 I fin fun (i : I) ↦ ec73929_6895_1_558 B K H a p ec_h0 (M i) (Y i)))) (∀ (i : I), @OAI.NumberTheory.ABC.Witt.Jet.{0, 0} p (ec73929_6895_1_529 B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ZMod p) (ZMod.commRing p) ec_h0 (ec73929_6895_1_577 B K H a p ec_h0 z) (ec73929_6895_1_546 B K H a p) (Y i) (ec73929_6895_1_559 B K H a p ec_h0 (Z i)))))))))))) ↦ @Exists.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_1957 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) fun (f : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_1957 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) ↦ @Exists.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_1958 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) fun (u : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_1958 B K H a) (ZMod p)
    (ec73929_6895_1_517 p ec_h0)) ↦ @OAI.NumberTheory.EffectiveVojta.Obstruction.HasAgreement (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_1958 B K H a) p (ec73929_6895_1_32 B K H a) ec_h0 (ec73929_6895_1_86 B) (ec73929_6895_1_46 B K H a) K (ec73929_6895_1_532 B K H a) x₀ F f u) h (ec73929_6895_1_1939 B K H a p ec_h0 g x₀ hx ne F I fin V W')

omit g [Fact p.Prime] in
theorem ec73929_6895_1_1985 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (x₀ : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int), @Eq.{1} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.decode B K H a x₀) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.z₀ B K H a) → @Ne.{1} (ZMod p) (@Int.cast.{0} (ZMod p) (@AddGroupWithOne.toIntCast.{0} (ZMod p) (@Ring.toAddGroupWithOne.{0} (ZMod p) (@DivisionRing.toRing.{0} (ZMod p) (@Field.toDivisionRing.{0} (ZMod p) (@ZMod.instField p ec_h0))))) (x₀ (@Option.none.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))))) (@OfNat.ofNat.{0} (ZMod p) (nat_lit 0) (@Zero.toOfNat0.{0} (ZMod p) (@MulZeroClass.toZero.{0} (ZMod p) (@instMulZeroClassOfSemiring.{0} (ZMod p) (@CommSemiring.toSemiring.{0} (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))))))) → ∀ (F : Finset.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int)) (I : Type) (fin : Fintype.{0} I) (V : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0)), (@Exists.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0)) fun (W' : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0)) ↦ @Exists.{1} (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0)) fun (M : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0)) ↦ @Exists.{1} (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0)) fun (Y : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0)) ↦ @Exists.{1} (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0)) fun (Z : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0)) ↦ And (@OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_342 B K H a))) (ZMod p) (ec73929_6895_1_330 p ec_h0) (@ec73929_6895_1_344 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_353 B K H a p)) V) (And (@OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_342 B K H a))) (ZMod p) (ec73929_6895_1_330 p ec_h0) (@ec73929_6895_1_344 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_353 B K H a p)) W') (And (∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_342 B K H a))) (ZMod p) (ec73929_6895_1_330 p ec_h0) (@ec73929_6895_1_344 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_353 B K H a p)) (M i)) (And (∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_342 B K H a))) (ZMod p) (ec73929_6895_1_330 p ec_h0) (@ec73929_6895_1_344 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_353 B K H a p)) (Y i)) (And (∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_342 B K H a))) (ZMod p) (ec73929_6895_1_330 p ec_h0) (@ec73929_6895_1_344 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_353 B K H a p)) (Z i)) (And (@OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_342 B K H a))) (ZMod p) (ec73929_6895_1_330 p ec_h0) (@OAI.NumberTheory.ABC.Witt.scaledWt.{0} (ec73929_6895_1_342 B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p (ec73929_6895_1_340 B K H a)) (ec73929_6895_1_49 (ec73929_6895_1_336 B K H a) (ec73929_6895_1_353 B K H a p)) V) (And (∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_342 B K H a))) (ZMod p) (ec73929_6895_1_330 p ec_h0) (@OAI.NumberTheory.ABC.Witt.scaledWt.{0} (ec73929_6895_1_342 B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p (ec73929_6895_1_340 B K H a)) (ec73929_6895_1_49 (ec73929_6895_1_50 (ec73929_6895_1_340 B K H a (ec73929_6895_1_63 B K H a)) (ec73929_6895_1_83 B)) (ec73929_6895_1_353 B K H a p)) (Y i)) (And (@Ne.{1} (ZMod p) (ec73929_6895_1_388 B K H a p ec_h0 V) (ec73929_6895_1_325 p ec_h0)) (∀ (z : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int), @Membership.mem.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int) (Finset.{0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int)) (@SetLike.instMembership.{0, 0} (Finset.{0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int)) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int) (@Finset.instSetLike.{0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int))) (ec73929_6895_1_174 B K H a F) z → And (@OAI.NumberTheory.ABC.Witt.Jet.{0, 0} p (ec73929_6895_1_342 B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ZMod p) (ZMod.commRing p) ec_h0 (ec73929_6895_1_407 B K H a p ec_h0 z) (ec73929_6895_1_354 B K H a p) V (ec73929_6895_1_397 B K H a p ec_h0 (ec73929_6895_1_403 B K H a p ec_h0 W') (ec73929_6895_1_416 B K H a p ec_h0 I fin fun (i : I) ↦ ec73929_6895_1_370 B K H a p ec_h0 (M i) (Y i)))) (∀ (i : I), @OAI.NumberTheory.ABC.Witt.Jet.{0, 0} p (ec73929_6895_1_342 B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ZMod p) (ZMod.commRing p) ec_h0 (ec73929_6895_1_407 B K H a p ec_h0 z) (ec73929_6895_1_354 B K H a p) (Y i) (ec73929_6895_1_394 B K H a p ec_h0 (Z i)))))))))))) → @Exists.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_1983 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0)) fun (f : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_1983 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0)) ↦ @Exists.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_1984 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0)) fun (u : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_1984 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0)) ↦ @OAI.NumberTheory.EffectiveVojta.Obstruction.HasAgreement (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_1984 B K H a) p (ec73929_6895_1_32 B K H a) ec_h0 (ec73929_6895_1_86 B) (ec73929_6895_1_46 B K H a) K (ec73929_6895_1_439 B K H a) x₀ F f u :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (x₀ : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) (hx : @Eq.{1} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.decode B K H a x₀) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.z₀ B K H a)) (ne : @Ne.{1} (ZMod p) (@Int.cast.{0} (ZMod p) (@AddGroupWithOne.toIntCast.{0} (ZMod p) (@Ring.toAddGroupWithOne.{0} (ZMod p) (@DivisionRing.toRing.{0} (ZMod p) (@Field.toDivisionRing.{0} (ZMod p) (@ZMod.instField p ec_h0))))) (x₀ (@Option.none.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))))) (@OfNat.ofNat.{0} (ZMod p) (nat_lit 0) (@Zero.toOfNat0.{0} (ZMod p) (@MulZeroClass.toZero.{0} (ZMod p) (@instMulZeroClassOfSemiring.{0} (ZMod p) (@CommSemiring.toSemiring.{0} (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0))))))))) (F : Finset.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int)) (I : Type) (fin : Fintype.{0} I) (V : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0}
    (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0)) (h : @Exists.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0)) fun (W' : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0)) ↦ @Exists.{1} (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0)) fun (M : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0)) ↦ @Exists.{1} (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0)) fun (Y : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0)) ↦ @Exists.{1} (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a))
    (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0)) fun (Z : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0)) ↦ And (@OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_342 B K H a))) (ZMod p) (ec73929_6895_1_330 p ec_h0) (@ec73929_6895_1_344 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_353 B K H a p)) V) (And (@OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_342 B K H a))) (ZMod p) (ec73929_6895_1_330 p ec_h0) (@ec73929_6895_1_344 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_353 B K H a p)) W') (And (∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_342 B K H a))) (ZMod p) (ec73929_6895_1_330 p ec_h0) (@ec73929_6895_1_344 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_353 B K H a p)) (M i)) (And (∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0}
    (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_342 B K H a))) (ZMod p) (ec73929_6895_1_330 p ec_h0) (@ec73929_6895_1_344 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_353 B K H a p)) (Y i)) (And (∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_342 B K H a))) (ZMod p) (ec73929_6895_1_330 p ec_h0) (@ec73929_6895_1_344 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_353 B K H a p)) (Z i)) (And (@OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_342 B K H a))) (ZMod p) (ec73929_6895_1_330 p ec_h0) (@OAI.NumberTheory.ABC.Witt.scaledWt.{0} (ec73929_6895_1_342 B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p (ec73929_6895_1_340 B K H a)) (ec73929_6895_1_49 (ec73929_6895_1_336 B K H a) (ec73929_6895_1_353 B K H a p)) V) (And (∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_342 B K H a))) (ZMod p) (ec73929_6895_1_330 p ec_h0) (@OAI.NumberTheory.ABC.Witt.scaledWt.{0} (ec73929_6895_1_342 B K H a)
    (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p (ec73929_6895_1_340 B K H a)) (ec73929_6895_1_49 (ec73929_6895_1_50 (ec73929_6895_1_340 B K H a (ec73929_6895_1_63 B K H a)) (ec73929_6895_1_83 B)) (ec73929_6895_1_353 B K H a p)) (Y i)) (And (@Ne.{1} (ZMod p) (ec73929_6895_1_388 B K H a p ec_h0 V) (ec73929_6895_1_325 p ec_h0)) (∀ (z : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int), @Membership.mem.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int) (Finset.{0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int)) (@SetLike.instMembership.{0, 0} (Finset.{0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int)) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int) (@Finset.instSetLike.{0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int))) (ec73929_6895_1_174 B K H a F) z → And (@OAI.NumberTheory.ABC.Witt.Jet.{0, 0} p (ec73929_6895_1_342 B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ZMod p) (ZMod.commRing p) ec_h0 (ec73929_6895_1_407 B K H a p ec_h0 z) (ec73929_6895_1_354 B K H a p) V (ec73929_6895_1_397 B K H a p ec_h0 (ec73929_6895_1_403 B K H a p ec_h0 W') (ec73929_6895_1_416 B K H a p ec_h0 I fin fun (i : I) ↦ ec73929_6895_1_370 B K H a p ec_h0 (M i) (Y i))))
    (∀ (i : I), @OAI.NumberTheory.ABC.Witt.Jet.{0, 0} p (ec73929_6895_1_342 B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ZMod p) (ZMod.commRing p) ec_h0 (ec73929_6895_1_407 B K H a p ec_h0 z) (ec73929_6895_1_354 B K H a p) (Y i) (ec73929_6895_1_394 B K H a p ec_h0 (Z i)))))))))))) ↦ @ec73929_6895_1_395 B K H a p ec_h0 (fun (W' : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0)) ↦ @Exists.{1} (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_1961 B K H a) (ZMod p) (ec73929_6895_1_1960 p ec_h0)) fun (M : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_1961 B K H a) (ZMod p) (ec73929_6895_1_1960 p ec_h0)) ↦ @Exists.{1} (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_1967 B K H a) (ZMod p) (ec73929_6895_1_1966 p ec_h0)) fun (Y : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_1967 B K H a) (ZMod p) (ec73929_6895_1_1966 p ec_h0)) ↦ @Exists.{1} (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a))
    (ec73929_6895_1_1974 B K H a) (ZMod p) (ec73929_6895_1_1972 p ec_h0)) fun (Z : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_1974 B K H a) (ZMod p) (ec73929_6895_1_1972 p ec_h0)) ↦ And (@OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1978 B K H a))) (ZMod p) (ec73929_6895_1_1972 p ec_h0) (@ec73929_6895_1_436 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_1981 B K H a p)) V) (And (@OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1978 B K H a))) (ZMod p) (ec73929_6895_1_1972 p ec_h0) (@ec73929_6895_1_436 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_1981 B K H a p)) W') (And (∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1978 B K H a))) (ZMod p) (ec73929_6895_1_1972 p ec_h0) (@ec73929_6895_1_436 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_1981 B K H a p)) (M i)) (And (∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0}
    (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1978 B K H a))) (ZMod p) (ec73929_6895_1_1972 p ec_h0) (@ec73929_6895_1_436 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_1981 B K H a p)) (Y i)) (And (∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1978 B K H a))) (ZMod p) (ec73929_6895_1_1972 p ec_h0) (@ec73929_6895_1_436 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_1981 B K H a p)) (Z i)) (And (@OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1978 B K H a))) (ZMod p) (ec73929_6895_1_1972 p ec_h0) (@OAI.NumberTheory.ABC.Witt.scaledWt.{0} (ec73929_6895_1_1978 B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p (ec73929_6895_1_1979 B K H a)) (ec73929_6895_1_49 (ec73929_6895_1_435 B K H a) (ec73929_6895_1_1981 B K H a p)) V) (And (∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_1978 B K H a))) (ZMod p) (ec73929_6895_1_1972 p ec_h0) (@OAI.NumberTheory.ABC.Witt.scaledWt.{0}
    (ec73929_6895_1_1978 B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p (ec73929_6895_1_1979 B K H a)) (ec73929_6895_1_49 (ec73929_6895_1_50 (ec73929_6895_1_1979 B K H a (ec73929_6895_1_63 B K H a)) (ec73929_6895_1_83 B)) (ec73929_6895_1_1981 B K H a p)) (Y i)) (And (@Ne.{1} (ZMod p) (ec73929_6895_1_504 B K H a p ec_h0 V) (ec73929_6895_1_428 p ec_h0)) (∀ (z : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int), @Membership.mem.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int) (Finset.{0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int)) (@SetLike.instMembership.{0, 0} (Finset.{0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int)) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int) (@Finset.instSetLike.{0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int))) (ec73929_6895_1_174 B K H a F) z → And (@OAI.NumberTheory.ABC.Witt.Jet.{0, 0} p (ec73929_6895_1_1978 B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ZMod p) (ZMod.commRing p) ec_h0 (ec73929_6895_1_1982 B K H a p ec_h0 z) (ec73929_6895_1_1980 B K H a p) V (ec73929_6895_1_479 B K H a p ec_h0 (ec73929_6895_1_472 B K H a p ec_h0 W') (ec73929_6895_1_508 B K H a p ec_h0 I fin fun (i : I) ↦ ec73929_6895_1_490 B K H a p ec_h0
    (M i) (Y i)))) (∀ (i : I), @OAI.NumberTheory.ABC.Witt.Jet.{0, 0} p (ec73929_6895_1_1978 B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ZMod p) (ZMod.commRing p) ec_h0 (ec73929_6895_1_1982 B K H a p ec_h0 z) (ec73929_6895_1_1980 B K H a p) (Y i) (ec73929_6895_1_471 B K H a p ec_h0 (Z i)))))))))))) (fun (x : @Exists.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0)) fun (W' : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0)) ↦ @Exists.{1} (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0)) fun (M : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0)) ↦ @Exists.{1} (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0)) fun (Y : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a))
    (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0)) ↦ @Exists.{1} (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0)) fun (Z : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0)) ↦ And (@OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_437 B K H a))) (ZMod p) (ec73929_6895_1_425 p ec_h0) (@ec73929_6895_1_436 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_448 B K H a p)) V) (And (@OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_437 B K H a))) (ZMod p) (ec73929_6895_1_425 p ec_h0) (@ec73929_6895_1_436 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_448 B K H a p)) W') (And (∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_437 B K H a))) (ZMod p) (ec73929_6895_1_425 p ec_h0) (@ec73929_6895_1_436 B K H a
    (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_448 B K H a p)) (M i)) (And (∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_437 B K H a))) (ZMod p) (ec73929_6895_1_425 p ec_h0) (@ec73929_6895_1_436 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_448 B K H a p)) (Y i)) (And (∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_437 B K H a))) (ZMod p) (ec73929_6895_1_425 p ec_h0) (@ec73929_6895_1_436 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_448 B K H a p)) (Z i)) (And (@OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_437 B K H a))) (ZMod p) (ec73929_6895_1_425 p ec_h0) (@OAI.NumberTheory.ABC.Witt.scaledWt.{0} (ec73929_6895_1_437 B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p (ec73929_6895_1_432 B K H a)) (ec73929_6895_1_49 (ec73929_6895_1_435 B K H a) (ec73929_6895_1_448 B K H a p)) V) (And (∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0}
    (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_437 B K H a))) (ZMod p) (ec73929_6895_1_425 p ec_h0) (@OAI.NumberTheory.ABC.Witt.scaledWt.{0} (ec73929_6895_1_437 B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p (ec73929_6895_1_432 B K H a)) (ec73929_6895_1_49 (ec73929_6895_1_50 (ec73929_6895_1_432 B K H a (ec73929_6895_1_63 B K H a)) (ec73929_6895_1_83 B)) (ec73929_6895_1_448 B K H a p)) (Y i)) (And (@Ne.{1} (ZMod p) (ec73929_6895_1_504 B K H a p ec_h0 V) (ec73929_6895_1_428 p ec_h0)) (∀ (z : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int), @Membership.mem.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int) (Finset.{0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int)) (@SetLike.instMembership.{0, 0} (Finset.{0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int)) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int) (@Finset.instSetLike.{0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int))) (ec73929_6895_1_174 B K H a F) z → And (@OAI.NumberTheory.ABC.Witt.Jet.{0, 0} p (ec73929_6895_1_437 B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ZMod p) (ZMod.commRing p) ec_h0 (ec73929_6895_1_478 B K H a p ec_h0 z)
    (ec73929_6895_1_444 B K H a p) V (ec73929_6895_1_479 B K H a p ec_h0 (ec73929_6895_1_472 B K H a p ec_h0 W') (ec73929_6895_1_508 B K H a p ec_h0 I fin fun (i : I) ↦ ec73929_6895_1_490 B K H a p ec_h0 (M i) (Y i)))) (∀ (i : I), @OAI.NumberTheory.ABC.Witt.Jet.{0, 0} p (ec73929_6895_1_437 B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ZMod p) (ZMod.commRing p) ec_h0 (ec73929_6895_1_478 B K H a p ec_h0 z) (ec73929_6895_1_444 B K H a p) (Y i) (ec73929_6895_1_471 B K H a p ec_h0 (Z i)))))))))))) ↦ @Exists.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_1983 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0)) fun (f : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_1983 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0)) ↦ @Exists.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_1984 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0)) fun (u : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_1984 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0)) ↦ @OAI.NumberTheory.EffectiveVojta.Obstruction.HasAgreement (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_1984 B K H a) p (ec73929_6895_1_32 B K H a) ec_h0
    (ec73929_6895_1_86 B) (ec73929_6895_1_46 B K H a) K (ec73929_6895_1_439 B K H a) x₀ F f u) h (ec73929_6895_1_1959 B K H a p ec_h0 g x₀ hx ne F I fin V)

omit g [Fact p.Prime] in
theorem ec73929_6895_1_2017 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (x₀ : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int), @Eq.{1} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.decode B K H a x₀) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.z₀ B K H a) → @Ne.{1} (ZMod p) (@Int.cast.{0} (ZMod p) (@AddGroupWithOne.toIntCast.{0} (ZMod p) (@Ring.toAddGroupWithOne.{0} (ZMod p) (@DivisionRing.toRing.{0} (ZMod p) (@Field.toDivisionRing.{0} (ZMod p) (@ZMod.instField p ec_h0))))) (x₀ (@Option.none.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))))) (@OfNat.ofNat.{0} (ZMod p) (nat_lit 0) (@Zero.toOfNat0.{0} (ZMod p) (@MulZeroClass.toZero.{0} (ZMod p) (@instMulZeroClassOfSemiring.{0} (ZMod p) (@CommSemiring.toSemiring.{0} (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))))))) → ∀ (F : Finset.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int)) (I : Type) (fin : Fintype.{0} I), (@Exists.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_247 B K H a) (ZMod p) (ec73929_6895_1_235 p ec_h0)) fun (V : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_247 B K H a) (ZMod p) (ec73929_6895_1_235 p ec_h0)) ↦ @Exists.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_247 B K H a) (ZMod p) (ec73929_6895_1_235 p ec_h0)) fun (W' : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_247 B K H a) (ZMod p) (ec73929_6895_1_235 p ec_h0)) ↦ @Exists.{1} (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_247 B K H a) (ZMod p) (ec73929_6895_1_235 p ec_h0)) fun (M : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_247 B K H a) (ZMod p) (ec73929_6895_1_235 p ec_h0)) ↦ @Exists.{1} (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_247 B K H a) (ZMod p) (ec73929_6895_1_235 p ec_h0)) fun (Y : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_247 B K H a) (ZMod p) (ec73929_6895_1_235 p ec_h0)) ↦ @Exists.{1} (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_247 B K H a) (ZMod p) (ec73929_6895_1_235 p ec_h0)) fun (Z : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_247 B K H a) (ZMod p) (ec73929_6895_1_235 p ec_h0)) ↦ And (@OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_247 B K H a))) (ZMod p) (ec73929_6895_1_235 p ec_h0) (@ec73929_6895_1_245 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_264 B K H a p)) V) (And (@OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_247 B K H a))) (ZMod p) (ec73929_6895_1_235 p ec_h0) (@ec73929_6895_1_245 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_264 B K H a p)) W') (And (∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_247 B K H a))) (ZMod p) (ec73929_6895_1_235 p ec_h0) (@ec73929_6895_1_245 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_264 B K H a p)) (M i)) (And (∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_247 B K H a))) (ZMod p) (ec73929_6895_1_235 p ec_h0) (@ec73929_6895_1_245 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_264 B K H a p)) (Y i)) (And (∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_247 B K H a))) (ZMod p) (ec73929_6895_1_235 p ec_h0) (@ec73929_6895_1_245 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_264 B K H a p)) (Z i)) (And (@OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_247 B K H a))) (ZMod p) (ec73929_6895_1_235 p ec_h0) (@OAI.NumberTheory.ABC.Witt.scaledWt.{0} (ec73929_6895_1_247 B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p (ec73929_6895_1_240 B K H a)) (ec73929_6895_1_49 (ec73929_6895_1_246 B K H a) (ec73929_6895_1_264 B K H a p)) V) (And (∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_247 B K H a))) (ZMod p) (ec73929_6895_1_235 p ec_h0) (@OAI.NumberTheory.ABC.Witt.scaledWt.{0} (ec73929_6895_1_247 B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p (ec73929_6895_1_240 B K H a)) (ec73929_6895_1_49 (ec73929_6895_1_50 (ec73929_6895_1_240 B K H a (ec73929_6895_1_63 B K H a)) (ec73929_6895_1_83 B)) (ec73929_6895_1_264 B K H a p)) (Y i)) (And (@Ne.{1} (ZMod p) (ec73929_6895_1_296 B K H a p ec_h0 V) (ec73929_6895_1_231 p ec_h0)) (∀ (z : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int), @Membership.mem.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int) (Finset.{0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int)) (@SetLike.instMembership.{0, 0} (Finset.{0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int)) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int) (@Finset.instSetLike.{0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int))) (ec73929_6895_1_174 B K H a F) z → And (@OAI.NumberTheory.ABC.Witt.Jet.{0, 0} p (ec73929_6895_1_247 B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ZMod p) (ZMod.commRing p) ec_h0 (ec73929_6895_1_287 B K H a p ec_h0 z) (ec73929_6895_1_263 B K H a p) V (ec73929_6895_1_266 B K H a p ec_h0 (ec73929_6895_1_277 B K H a p ec_h0 W') (ec73929_6895_1_322 B K H a p ec_h0 I (@Finset.univ.{0} I fin) fun (i : I) ↦ ec73929_6895_1_270 B K H a p ec_h0 (M i) (Y i)))) (∀ (i : I), @OAI.NumberTheory.ABC.Witt.Jet.{0, 0} p (ec73929_6895_1_247 B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ZMod p) (ZMod.commRing p) ec_h0 (ec73929_6895_1_287 B K H a p ec_h0 z) (ec73929_6895_1_263 B K H a p) (Y i) (ec73929_6895_1_303 B K H a p ec_h0 (Z i)))))))))))) → @Exists.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_2015 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0)) fun (f : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_2015 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0)) ↦ @Exists.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_2016 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0)) fun (u : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_2016 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0)) ↦ @OAI.NumberTheory.EffectiveVojta.Obstruction.HasAgreement (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_2016 B K H a) p (ec73929_6895_1_32 B K H a) ec_h0 (ec73929_6895_1_86 B) (ec73929_6895_1_46 B K H a) K (ec73929_6895_1_343 B K H a) x₀ F f u :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (x₀ : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) (hx : @Eq.{1} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.decode B K H a x₀) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.z₀ B K H a)) (ne : @Ne.{1} (ZMod p) (@Int.cast.{0} (ZMod p) (@AddGroupWithOne.toIntCast.{0} (ZMod p) (@Ring.toAddGroupWithOne.{0} (ZMod p) (@DivisionRing.toRing.{0} (ZMod p) (@Field.toDivisionRing.{0} (ZMod p) (@ZMod.instField p ec_h0))))) (x₀ (@Option.none.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))))) (@OfNat.ofNat.{0} (ZMod p) (nat_lit 0) (@Zero.toOfNat0.{0} (ZMod p) (@MulZeroClass.toZero.{0} (ZMod p) (@instMulZeroClassOfSemiring.{0} (ZMod p) (@CommSemiring.toSemiring.{0} (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0))))))))) (F : Finset.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int)) (I : Type) (fin : Fintype.{0} I) (h : @Exists.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0}
    (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_247 B K H a) (ZMod p) (ec73929_6895_1_235 p ec_h0)) fun (V : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_247 B K H a) (ZMod p) (ec73929_6895_1_235 p ec_h0)) ↦ @Exists.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_247 B K H a) (ZMod p) (ec73929_6895_1_235 p ec_h0)) fun (W' : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_247 B K H a) (ZMod p) (ec73929_6895_1_235 p ec_h0)) ↦ @Exists.{1} (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_247 B K H a) (ZMod p) (ec73929_6895_1_235 p ec_h0)) fun (M : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_247 B K H a) (ZMod p) (ec73929_6895_1_235 p ec_h0)) ↦ @Exists.{1} (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_247 B K H a) (ZMod p) (ec73929_6895_1_235 p ec_h0)) fun (Y : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a))
    (ec73929_6895_1_247 B K H a) (ZMod p) (ec73929_6895_1_235 p ec_h0)) ↦ @Exists.{1} (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_247 B K H a) (ZMod p) (ec73929_6895_1_235 p ec_h0)) fun (Z : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_247 B K H a) (ZMod p) (ec73929_6895_1_235 p ec_h0)) ↦ And (@OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_247 B K H a))) (ZMod p) (ec73929_6895_1_235 p ec_h0) (@ec73929_6895_1_245 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_264 B K H a p)) V) (And (@OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_247 B K H a))) (ZMod p) (ec73929_6895_1_235 p ec_h0) (@ec73929_6895_1_245 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_264 B K H a p)) W') (And (∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_247 B K H a))) (ZMod p) (ec73929_6895_1_235 p ec_h0) (@ec73929_6895_1_245 B K H a
    (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_264 B K H a p)) (M i)) (And (∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_247 B K H a))) (ZMod p) (ec73929_6895_1_235 p ec_h0) (@ec73929_6895_1_245 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_264 B K H a p)) (Y i)) (And (∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_247 B K H a))) (ZMod p) (ec73929_6895_1_235 p ec_h0) (@ec73929_6895_1_245 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_264 B K H a p)) (Z i)) (And (@OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_247 B K H a))) (ZMod p) (ec73929_6895_1_235 p ec_h0) (@OAI.NumberTheory.ABC.Witt.scaledWt.{0} (ec73929_6895_1_247 B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p (ec73929_6895_1_240 B K H a)) (ec73929_6895_1_49 (ec73929_6895_1_246 B K H a) (ec73929_6895_1_264 B K H a p)) V) (And (∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0}
    (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_247 B K H a))) (ZMod p) (ec73929_6895_1_235 p ec_h0) (@OAI.NumberTheory.ABC.Witt.scaledWt.{0} (ec73929_6895_1_247 B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p (ec73929_6895_1_240 B K H a)) (ec73929_6895_1_49 (ec73929_6895_1_50 (ec73929_6895_1_240 B K H a (ec73929_6895_1_63 B K H a)) (ec73929_6895_1_83 B)) (ec73929_6895_1_264 B K H a p)) (Y i)) (And (@Ne.{1} (ZMod p) (ec73929_6895_1_296 B K H a p ec_h0 V) (ec73929_6895_1_231 p ec_h0)) (∀ (z : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int), @Membership.mem.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int) (Finset.{0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int)) (@SetLike.instMembership.{0, 0} (Finset.{0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int)) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int) (@Finset.instSetLike.{0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int))) (ec73929_6895_1_174 B K H a F) z → And (@OAI.NumberTheory.ABC.Witt.Jet.{0, 0} p (ec73929_6895_1_247 B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ZMod p) (ZMod.commRing p) ec_h0 (ec73929_6895_1_287 B K H a p ec_h0 z)
    (ec73929_6895_1_263 B K H a p) V (ec73929_6895_1_266 B K H a p ec_h0 (ec73929_6895_1_277 B K H a p ec_h0 W') (ec73929_6895_1_322 B K H a p ec_h0 I (@Finset.univ.{0} I fin) fun (i : I) ↦ ec73929_6895_1_270 B K H a p ec_h0 (M i) (Y i)))) (∀ (i : I), @OAI.NumberTheory.ABC.Witt.Jet.{0, 0} p (ec73929_6895_1_247 B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ZMod p) (ZMod.commRing p) ec_h0 (ec73929_6895_1_287 B K H a p ec_h0 z) (ec73929_6895_1_263 B K H a p) (Y i) (ec73929_6895_1_303 B K H a p ec_h0 (Z i)))))))))))) ↦ @ec73929_6895_1_395 B K H a p ec_h0 (fun (V : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0)) ↦ @Exists.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_1988 B K H a) (ZMod p) (ec73929_6895_1_1986 p ec_h0)) fun (W' : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_1988 B K H a) (ZMod p) (ec73929_6895_1_1986 p ec_h0)) ↦ @Exists.{1} (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_1994 B K H a) (ZMod p) (ec73929_6895_1_1992 p ec_h0)) fun (M : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a))
    (ec73929_6895_1_1994 B K H a) (ZMod p) (ec73929_6895_1_1992 p ec_h0)) ↦ @Exists.{1} (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_2000 B K H a) (ZMod p) (ec73929_6895_1_1998 p ec_h0)) fun (Y : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_2000 B K H a) (ZMod p) (ec73929_6895_1_1998 p ec_h0)) ↦ @Exists.{1} (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_2006 B K H a) (ZMod p) (ec73929_6895_1_2004 p ec_h0)) fun (Z : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_2006 B K H a) (ZMod p) (ec73929_6895_1_2004 p ec_h0)) ↦ And (@OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_2011 B K H a))) (ZMod p) (ec73929_6895_1_2004 p ec_h0) (@ec73929_6895_1_344 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_2012 B K H a p)) V) (And (@OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_2011 B K H a))) (ZMod p) (ec73929_6895_1_2004 p ec_h0)
    (@ec73929_6895_1_344 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_2012 B K H a p)) W') (And (∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_2011 B K H a))) (ZMod p) (ec73929_6895_1_2004 p ec_h0) (@ec73929_6895_1_344 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_2012 B K H a p)) (M i)) (And (∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_2011 B K H a))) (ZMod p) (ec73929_6895_1_2004 p ec_h0) (@ec73929_6895_1_344 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_2012 B K H a p)) (Y i)) (And (∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_2011 B K H a))) (ZMod p) (ec73929_6895_1_2004 p ec_h0) (@ec73929_6895_1_344 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_2012 B K H a p)) (Z i)) (And (@OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a))
    (Fin (ec73929_6895_1_2011 B K H a))) (ZMod p) (ec73929_6895_1_2004 p ec_h0) (@OAI.NumberTheory.ABC.Witt.scaledWt.{0} (ec73929_6895_1_2011 B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p (ec73929_6895_1_2010 B K H a)) (ec73929_6895_1_49 (ec73929_6895_1_336 B K H a) (ec73929_6895_1_2012 B K H a p)) V) (And (∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_2011 B K H a))) (ZMod p) (ec73929_6895_1_2004 p ec_h0) (@OAI.NumberTheory.ABC.Witt.scaledWt.{0} (ec73929_6895_1_2011 B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p (ec73929_6895_1_2010 B K H a)) (ec73929_6895_1_49 (ec73929_6895_1_50 (ec73929_6895_1_2010 B K H a (ec73929_6895_1_63 B K H a)) (ec73929_6895_1_83 B)) (ec73929_6895_1_2012 B K H a p)) (Y i)) (And (@Ne.{1} (ZMod p) (ec73929_6895_1_388 B K H a p ec_h0 V) (ec73929_6895_1_325 p ec_h0)) (∀ (z : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int), @Membership.mem.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int) (Finset.{0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int)) (@SetLike.instMembership.{0, 0} (Finset.{0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int)) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int)
    (@Finset.instSetLike.{0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int))) (ec73929_6895_1_174 B K H a F) z → And (@OAI.NumberTheory.ABC.Witt.Jet.{0, 0} p (ec73929_6895_1_2011 B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ZMod p) (ZMod.commRing p) ec_h0 (ec73929_6895_1_2014 B K H a p ec_h0 z) (ec73929_6895_1_2013 B K H a p) V (ec73929_6895_1_397 B K H a p ec_h0 (ec73929_6895_1_403 B K H a p ec_h0 W') (ec73929_6895_1_416 B K H a p ec_h0 I fin fun (i : I) ↦ ec73929_6895_1_370 B K H a p ec_h0 (M i) (Y i)))) (∀ (i : I), @OAI.NumberTheory.ABC.Witt.Jet.{0, 0} p (ec73929_6895_1_2011 B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ZMod p) (ZMod.commRing p) ec_h0 (ec73929_6895_1_2014 B K H a p ec_h0 z) (ec73929_6895_1_2013 B K H a p) (Y i) (ec73929_6895_1_394 B K H a p ec_h0 (Z i)))))))))))) (fun (x : @Exists.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0)) fun (V : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0)) ↦ @Exists.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a)
    (ZMod p) (ec73929_6895_1_330 p ec_h0)) fun (W' : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0)) ↦ @Exists.{1} (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0)) fun (M : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0)) ↦ @Exists.{1} (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0)) fun (Y : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0)) ↦ @Exists.{1} (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0)) fun (Z : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0)) ↦ And (@OAI.NumberTheory.ABC.Witt.Deg.{0, 0}
    (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_342 B K H a))) (ZMod p) (ec73929_6895_1_330 p ec_h0) (@ec73929_6895_1_344 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_353 B K H a p)) V) (And (@OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_342 B K H a))) (ZMod p) (ec73929_6895_1_330 p ec_h0) (@ec73929_6895_1_344 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_353 B K H a p)) W') (And (∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_342 B K H a))) (ZMod p) (ec73929_6895_1_330 p ec_h0) (@ec73929_6895_1_344 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_353 B K H a p)) (M i)) (And (∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_342 B K H a))) (ZMod p) (ec73929_6895_1_330 p ec_h0) (@ec73929_6895_1_344 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_353 B K H a p))
    (Y i)) (And (∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_342 B K H a))) (ZMod p) (ec73929_6895_1_330 p ec_h0) (@ec73929_6895_1_344 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_353 B K H a p)) (Z i)) (And (@OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_342 B K H a))) (ZMod p) (ec73929_6895_1_330 p ec_h0) (@OAI.NumberTheory.ABC.Witt.scaledWt.{0} (ec73929_6895_1_342 B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p (ec73929_6895_1_340 B K H a)) (ec73929_6895_1_49 (ec73929_6895_1_336 B K H a) (ec73929_6895_1_353 B K H a p)) V) (And (∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_342 B K H a))) (ZMod p) (ec73929_6895_1_330 p ec_h0) (@OAI.NumberTheory.ABC.Witt.scaledWt.{0} (ec73929_6895_1_342 B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p (ec73929_6895_1_340 B K H a)) (ec73929_6895_1_49 (ec73929_6895_1_50 (ec73929_6895_1_340 B K H a (ec73929_6895_1_63 B K H a)) (ec73929_6895_1_83 B)) (ec73929_6895_1_353 B K H a p)) (Y i)) (And (@Ne.{1} (ZMod p) (ec73929_6895_1_388 B K H a p ec_h0 V)
    (ec73929_6895_1_325 p ec_h0)) (∀ (z : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int), @Membership.mem.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int) (Finset.{0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int)) (@SetLike.instMembership.{0, 0} (Finset.{0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int)) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int) (@Finset.instSetLike.{0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int))) (ec73929_6895_1_174 B K H a F) z → And (@OAI.NumberTheory.ABC.Witt.Jet.{0, 0} p (ec73929_6895_1_342 B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ZMod p) (ZMod.commRing p) ec_h0 (ec73929_6895_1_407 B K H a p ec_h0 z) (ec73929_6895_1_354 B K H a p) V (ec73929_6895_1_397 B K H a p ec_h0 (ec73929_6895_1_403 B K H a p ec_h0 W') (ec73929_6895_1_416 B K H a p ec_h0 I fin fun (i : I) ↦ ec73929_6895_1_370 B K H a p ec_h0 (M i) (Y i)))) (∀ (i : I), @OAI.NumberTheory.ABC.Witt.Jet.{0, 0} p (ec73929_6895_1_342 B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ZMod p) (ZMod.commRing p) ec_h0 (ec73929_6895_1_407 B K H a p ec_h0 z) (ec73929_6895_1_354 B K H a p) (Y i) (ec73929_6895_1_394 B K H a p ec_h0 (Z i)))))))))))) ↦ @Exists.{1}
    (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_2015 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0)) fun (f : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_2015 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0)) ↦ @Exists.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_2016 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0)) fun (u : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_2016 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0)) ↦ @OAI.NumberTheory.EffectiveVojta.Obstruction.HasAgreement (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_2016 B K H a) p (ec73929_6895_1_32 B K H a) ec_h0 (ec73929_6895_1_86 B) (ec73929_6895_1_46 B K H a) K (ec73929_6895_1_343 B K H a) x₀ F f u) h (ec73929_6895_1_1985 B K H a p ec_h0 g x₀ hx ne F I fin)

omit g [Fact p.Prime] in
theorem ec73929_6895_1_2055 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (x₀ : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int), @Eq.{1} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.decode B K H a x₀) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.z₀ B K H a) → @Ne.{1} (ZMod p) (@Int.cast.{0} (ZMod p) (@AddGroupWithOne.toIntCast.{0} (ZMod p) (@Ring.toAddGroupWithOne.{0} (ZMod p) (@DivisionRing.toRing.{0} (ZMod p) (@Field.toDivisionRing.{0} (ZMod p) (@ZMod.instField p ec_h0))))) (x₀ (@Option.none.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))))) (@OfNat.ofNat.{0} (ZMod p) (nat_lit 0) (@Zero.toOfNat0.{0} (ZMod p) (@MulZeroClass.toZero.{0} (ZMod p) (@instMulZeroClassOfSemiring.{0} (ZMod p) (@CommSemiring.toSemiring.{0} (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))))))) → ∀ (F : Finset.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int)) (I : Type), (@Exists.{1} (Fintype.{0} I) fun (x : Fintype.{0} I) ↦ @Exists.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) fun (V : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) ↦ @Exists.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) fun (W' : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) ↦ @Exists.{1} (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) fun (M : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) ↦ @Exists.{1} (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) fun (Y : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) ↦ @Exists.{1} (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) fun (Z : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) ↦ And (@OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_39 B K H a))) (ZMod p) (ec73929_6895_1_59 p ec_h0) (@ec73929_6895_1_47 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_61 B K H a p)) V) (And (@OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_39 B K H a))) (ZMod p) (ec73929_6895_1_59 p ec_h0) (@ec73929_6895_1_47 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_61 B K H a p)) W') (And (∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_39 B K H a))) (ZMod p) (ec73929_6895_1_59 p ec_h0) (@ec73929_6895_1_47 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_61 B K H a p)) (M i)) (And (∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_39 B K H a))) (ZMod p) (ec73929_6895_1_59 p ec_h0) (@ec73929_6895_1_47 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_61 B K H a p)) (Y i)) (And (∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_39 B K H a))) (ZMod p) (ec73929_6895_1_59 p ec_h0) (@ec73929_6895_1_47 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_61 B K H a p)) (Z i)) (And (@OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_39 B K H a))) (ZMod p) (ec73929_6895_1_59 p ec_h0) (@OAI.NumberTheory.ABC.Witt.scaledWt.{0} (ec73929_6895_1_39 B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p (ec73929_6895_1_72 B K H a)) (ec73929_6895_1_49 (ec73929_6895_1_128 B K H a) (ec73929_6895_1_61 B K H a p)) V) (And (∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_39 B K H a))) (ZMod p) (ec73929_6895_1_59 p ec_h0) (@OAI.NumberTheory.ABC.Witt.scaledWt.{0} (ec73929_6895_1_39 B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p (ec73929_6895_1_72 B K H a)) (ec73929_6895_1_49 (ec73929_6895_1_50 (ec73929_6895_1_72 B K H a (ec73929_6895_1_63 B K H a)) (ec73929_6895_1_83 B)) (ec73929_6895_1_61 B K H a p)) (Y i)) (And (@Ne.{1} (ZMod p) (ec73929_6895_1_215 B K H a p ec_h0 V) (ec73929_6895_1_122 p ec_h0)) (∀ (z : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int), @Membership.mem.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int) (Finset.{0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int)) (@SetLike.instMembership.{0, 0} (Finset.{0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int)) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int) (@Finset.instSetLike.{0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int))) (ec73929_6895_1_174 B K H a F) z → And (@OAI.NumberTheory.ABC.Witt.Jet.{0, 0} p (ec73929_6895_1_39 B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ZMod p) (ZMod.commRing p) ec_h0 (ec73929_6895_1_74 B K H a p ec_h0 z) (ec73929_6895_1_125 B K H a p) V (ec73929_6895_1_199 B K H a p ec_h0 (ec73929_6895_1_217 B K H a p ec_h0 W') (@Finset.sum.{0, 0} I (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (ec73929_6895_1_134 B K H a p ec_h0) (@Finset.univ.{0} I x) fun (i : I) ↦ ec73929_6895_1_195 B K H a p ec_h0 (M i) (Y i)))) (∀ (i : I), @OAI.NumberTheory.ABC.Witt.Jet.{0, 0} p (ec73929_6895_1_39 B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ZMod p) (ZMod.commRing p) ec_h0 (ec73929_6895_1_74 B K H a p ec_h0 z) (ec73929_6895_1_125 B K H a p) (Y i) (ec73929_6895_1_198 B K H a p ec_h0 (Z i)))))))))))) → @Exists.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_2053 B K H a) (ZMod p) (ec73929_6895_1_235 p ec_h0)) fun (f : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_2053 B K H a) (ZMod p) (ec73929_6895_1_235 p ec_h0)) ↦ @Exists.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_2054 B K H a) (ZMod p) (ec73929_6895_1_235 p ec_h0)) fun (u : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_2054 B K H a) (ZMod p) (ec73929_6895_1_235 p ec_h0)) ↦ @OAI.NumberTheory.EffectiveVojta.Obstruction.HasAgreement (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_2054 B K H a) p (ec73929_6895_1_32 B K H a) ec_h0 (ec73929_6895_1_86 B) (ec73929_6895_1_46 B K H a) K (ec73929_6895_1_241 B K H a) x₀ F f u :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (x₀ : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) (hx : @Eq.{1} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.decode B K H a x₀) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.z₀ B K H a)) (ne : @Ne.{1} (ZMod p) (@Int.cast.{0} (ZMod p) (@AddGroupWithOne.toIntCast.{0} (ZMod p) (@Ring.toAddGroupWithOne.{0} (ZMod p) (@DivisionRing.toRing.{0} (ZMod p) (@Field.toDivisionRing.{0} (ZMod p) (@ZMod.instField p ec_h0))))) (x₀ (@Option.none.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))))) (@OfNat.ofNat.{0} (ZMod p) (nat_lit 0) (@Zero.toOfNat0.{0} (ZMod p) (@MulZeroClass.toZero.{0} (ZMod p) (@instMulZeroClassOfSemiring.{0} (ZMod p) (@CommSemiring.toSemiring.{0} (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0))))))))) (F : Finset.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int)) (I : Type) (h : @Exists.{1} (Fintype.{0} I) fun (x : Fintype.{0} I) ↦ @Exists.{1}
    (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) fun (V : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) ↦ @Exists.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) fun (W' : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) ↦ @Exists.{1} (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) fun (M : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) ↦ @Exists.{1} (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) fun (Y : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a))
    (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) ↦ @Exists.{1} (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) fun (Z : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) ↦ And (@OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_39 B K H a))) (ZMod p) (ec73929_6895_1_59 p ec_h0) (@ec73929_6895_1_47 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_61 B K H a p)) V) (And (@OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_39 B K H a))) (ZMod p) (ec73929_6895_1_59 p ec_h0) (@ec73929_6895_1_47 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_61 B K H a p)) W') (And (∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_39 B K H a))) (ZMod p) (ec73929_6895_1_59 p ec_h0) (@ec73929_6895_1_47 B K H a (Option.{0}
    (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_61 B K H a p)) (M i)) (And (∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_39 B K H a))) (ZMod p) (ec73929_6895_1_59 p ec_h0) (@ec73929_6895_1_47 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_61 B K H a p)) (Y i)) (And (∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_39 B K H a))) (ZMod p) (ec73929_6895_1_59 p ec_h0) (@ec73929_6895_1_47 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_61 B K H a p)) (Z i)) (And (@OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_39 B K H a))) (ZMod p) (ec73929_6895_1_59 p ec_h0) (@OAI.NumberTheory.ABC.Witt.scaledWt.{0} (ec73929_6895_1_39 B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p (ec73929_6895_1_72 B K H a)) (ec73929_6895_1_49 (ec73929_6895_1_128 B K H a) (ec73929_6895_1_61 B K H a p)) V) (And (∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a))
    (Fin (ec73929_6895_1_39 B K H a))) (ZMod p) (ec73929_6895_1_59 p ec_h0) (@OAI.NumberTheory.ABC.Witt.scaledWt.{0} (ec73929_6895_1_39 B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p (ec73929_6895_1_72 B K H a)) (ec73929_6895_1_49 (ec73929_6895_1_50 (ec73929_6895_1_72 B K H a (ec73929_6895_1_63 B K H a)) (ec73929_6895_1_83 B)) (ec73929_6895_1_61 B K H a p)) (Y i)) (And (@Ne.{1} (ZMod p) (ec73929_6895_1_215 B K H a p ec_h0 V) (ec73929_6895_1_122 p ec_h0)) (∀ (z : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int), @Membership.mem.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int) (Finset.{0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int)) (@SetLike.instMembership.{0, 0} (Finset.{0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int)) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int) (@Finset.instSetLike.{0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int))) (ec73929_6895_1_174 B K H a F) z → And (@OAI.NumberTheory.ABC.Witt.Jet.{0, 0} p (ec73929_6895_1_39 B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ZMod p) (ZMod.commRing p) ec_h0 (ec73929_6895_1_74 B K H a p ec_h0 z) (ec73929_6895_1_125 B K H a p) V (ec73929_6895_1_199 B K H a p ec_h0 (ec73929_6895_1_217 B K H a p ec_h0 W')
    (@Finset.sum.{0, 0} I (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (ec73929_6895_1_134 B K H a p ec_h0) (@Finset.univ.{0} I x) fun (i : I) ↦ ec73929_6895_1_195 B K H a p ec_h0 (M i) (Y i)))) (∀ (i : I), @OAI.NumberTheory.ABC.Witt.Jet.{0, 0} p (ec73929_6895_1_39 B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ZMod p) (ZMod.commRing p) ec_h0 (ec73929_6895_1_74 B K H a p ec_h0 z) (ec73929_6895_1_125 B K H a p) (Y i) (ec73929_6895_1_198 B K H a p ec_h0 (Z i)))))))))))) ↦ @Exists.casesOn.{1} (Fintype.{0} I) (fun (x : Fintype.{0} I) ↦ @Exists.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_2019 B K H a) (ZMod p) (ec73929_6895_1_2018 p ec_h0)) fun (V : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_2019 B K H a) (ZMod p) (ec73929_6895_1_2018 p ec_h0)) ↦ @Exists.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_2025 B K H a) (ZMod p) (ec73929_6895_1_2024 p ec_h0)) fun (W' : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_2025 B K H a) (ZMod p)
    (ec73929_6895_1_2024 p ec_h0)) ↦ @Exists.{1} (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_2031 B K H a) (ZMod p) (ec73929_6895_1_2030 p ec_h0)) fun (M : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_2031 B K H a) (ZMod p) (ec73929_6895_1_2030 p ec_h0)) ↦ @Exists.{1} (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_2038 B K H a) (ZMod p) (ec73929_6895_1_2036 p ec_h0)) fun (Y : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_2038 B K H a) (ZMod p) (ec73929_6895_1_2036 p ec_h0)) ↦ @Exists.{1} (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_2044 B K H a) (ZMod p) (ec73929_6895_1_2042 p ec_h0)) fun (Z : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_2044 B K H a) (ZMod p) (ec73929_6895_1_2042 p ec_h0)) ↦ And (@OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_2048 B K H a))) (ZMod p) (ec73929_6895_1_2042 p ec_h0) (@ec73929_6895_1_245 B K H a
    (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_2051 B K H a p)) V) (And (@OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_2048 B K H a))) (ZMod p) (ec73929_6895_1_2042 p ec_h0) (@ec73929_6895_1_245 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_2051 B K H a p)) W') (And (∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_2048 B K H a))) (ZMod p) (ec73929_6895_1_2042 p ec_h0) (@ec73929_6895_1_245 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_2051 B K H a p)) (M i)) (And (∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_2048 B K H a))) (ZMod p) (ec73929_6895_1_2042 p ec_h0) (@ec73929_6895_1_245 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_2051 B K H a p)) (Y i)) (And (∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin
    (ec73929_6895_1_2048 B K H a))) (ZMod p) (ec73929_6895_1_2042 p ec_h0) (@ec73929_6895_1_245 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_2051 B K H a p)) (Z i)) (And (@OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_2048 B K H a))) (ZMod p) (ec73929_6895_1_2042 p ec_h0) (@OAI.NumberTheory.ABC.Witt.scaledWt.{0} (ec73929_6895_1_2048 B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p (ec73929_6895_1_2049 B K H a)) (ec73929_6895_1_49 (ec73929_6895_1_246 B K H a) (ec73929_6895_1_2051 B K H a p)) V) (And (∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_2048 B K H a))) (ZMod p) (ec73929_6895_1_2042 p ec_h0) (@OAI.NumberTheory.ABC.Witt.scaledWt.{0} (ec73929_6895_1_2048 B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p (ec73929_6895_1_2049 B K H a)) (ec73929_6895_1_49 (ec73929_6895_1_50 (ec73929_6895_1_2049 B K H a (ec73929_6895_1_63 B K H a)) (ec73929_6895_1_83 B)) (ec73929_6895_1_2051 B K H a p)) (Y i)) (And (@Ne.{1} (ZMod p) (ec73929_6895_1_296 B K H a p ec_h0 V) (ec73929_6895_1_231 p ec_h0)) (∀ (z : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int), @Membership.mem.{0, 0}
    (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int) (Finset.{0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int)) (@SetLike.instMembership.{0, 0} (Finset.{0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int)) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int) (@Finset.instSetLike.{0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int))) (ec73929_6895_1_174 B K H a F) z → And (@OAI.NumberTheory.ABC.Witt.Jet.{0, 0} p (ec73929_6895_1_2048 B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ZMod p) (ZMod.commRing p) ec_h0 (ec73929_6895_1_2052 B K H a p ec_h0 z) (ec73929_6895_1_2050 B K H a p) V (ec73929_6895_1_266 B K H a p ec_h0 (ec73929_6895_1_277 B K H a p ec_h0 W') (ec73929_6895_1_322 B K H a p ec_h0 I (@Finset.univ.{0} I x) fun (i : I) ↦ ec73929_6895_1_270 B K H a p ec_h0 (M i) (Y i)))) (∀ (i : I), @OAI.NumberTheory.ABC.Witt.Jet.{0, 0} p (ec73929_6895_1_2048 B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ZMod p) (ZMod.commRing p) ec_h0 (ec73929_6895_1_2052 B K H a p ec_h0 z) (ec73929_6895_1_2050 B K H a p) (Y i) (ec73929_6895_1_303 B K H a p ec_h0 (Z i)))))))))))) (fun (x : @Exists.{1} (Fintype.{0} I) fun (x : Fintype.{0} I) ↦ @Exists.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a))
    (ec73929_6895_1_247 B K H a) (ZMod p) (ec73929_6895_1_235 p ec_h0)) fun (V : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_247 B K H a) (ZMod p) (ec73929_6895_1_235 p ec_h0)) ↦ @Exists.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_247 B K H a) (ZMod p) (ec73929_6895_1_235 p ec_h0)) fun (W' : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_247 B K H a) (ZMod p) (ec73929_6895_1_235 p ec_h0)) ↦ @Exists.{1} (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_247 B K H a) (ZMod p) (ec73929_6895_1_235 p ec_h0)) fun (M : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_247 B K H a) (ZMod p) (ec73929_6895_1_235 p ec_h0)) ↦ @Exists.{1} (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_247 B K H a) (ZMod p) (ec73929_6895_1_235 p ec_h0)) fun (Y : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_247 B K H a) (ZMod p) (ec73929_6895_1_235 p ec_h0)) ↦ @Exists.{1}
    (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_247 B K H a) (ZMod p) (ec73929_6895_1_235 p ec_h0)) fun (Z : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_247 B K H a) (ZMod p) (ec73929_6895_1_235 p ec_h0)) ↦ And (@OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_247 B K H a))) (ZMod p) (ec73929_6895_1_235 p ec_h0) (@ec73929_6895_1_245 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_264 B K H a p)) V) (And (@OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_247 B K H a))) (ZMod p) (ec73929_6895_1_235 p ec_h0) (@ec73929_6895_1_245 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_264 B K H a p)) W') (And (∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_247 B K H a))) (ZMod p) (ec73929_6895_1_235 p ec_h0) (@ec73929_6895_1_245 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p)
    (ec73929_6895_1_49 B (ec73929_6895_1_264 B K H a p)) (M i)) (And (∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_247 B K H a))) (ZMod p) (ec73929_6895_1_235 p ec_h0) (@ec73929_6895_1_245 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_264 B K H a p)) (Y i)) (And (∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_247 B K H a))) (ZMod p) (ec73929_6895_1_235 p ec_h0) (@ec73929_6895_1_245 B K H a (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_264 B K H a p)) (Z i)) (And (@OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_247 B K H a))) (ZMod p) (ec73929_6895_1_235 p ec_h0) (@OAI.NumberTheory.ABC.Witt.scaledWt.{0} (ec73929_6895_1_247 B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p (ec73929_6895_1_240 B K H a)) (ec73929_6895_1_49 (ec73929_6895_1_246 B K H a) (ec73929_6895_1_264 B K H a p)) V) (And (∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin
    (ec73929_6895_1_247 B K H a))) (ZMod p) (ec73929_6895_1_235 p ec_h0) (@OAI.NumberTheory.ABC.Witt.scaledWt.{0} (ec73929_6895_1_247 B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p (ec73929_6895_1_240 B K H a)) (ec73929_6895_1_49 (ec73929_6895_1_50 (ec73929_6895_1_240 B K H a (ec73929_6895_1_63 B K H a)) (ec73929_6895_1_83 B)) (ec73929_6895_1_264 B K H a p)) (Y i)) (And (@Ne.{1} (ZMod p) (ec73929_6895_1_296 B K H a p ec_h0 V) (ec73929_6895_1_231 p ec_h0)) (∀ (z : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int), @Membership.mem.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int) (Finset.{0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int)) (@SetLike.instMembership.{0, 0} (Finset.{0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int)) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int) (@Finset.instSetLike.{0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int))) (ec73929_6895_1_174 B K H a F) z → And (@OAI.NumberTheory.ABC.Witt.Jet.{0, 0} p (ec73929_6895_1_247 B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ZMod p) (ZMod.commRing p) ec_h0 (ec73929_6895_1_287 B K H a p ec_h0 z) (ec73929_6895_1_263 B K H a p) V (ec73929_6895_1_266 B K H a p ec_h0 (ec73929_6895_1_277 B K H a p ec_h0 W')
    (ec73929_6895_1_322 B K H a p ec_h0 I (@Finset.univ.{0} I x) fun (i : I) ↦ ec73929_6895_1_270 B K H a p ec_h0 (M i) (Y i)))) (∀ (i : I), @OAI.NumberTheory.ABC.Witt.Jet.{0, 0} p (ec73929_6895_1_247 B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ZMod p) (ZMod.commRing p) ec_h0 (ec73929_6895_1_287 B K H a p ec_h0 z) (ec73929_6895_1_263 B K H a p) (Y i) (ec73929_6895_1_303 B K H a p ec_h0 (Z i)))))))))))) ↦ @Exists.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_2053 B K H a) (ZMod p) (ec73929_6895_1_235 p ec_h0)) fun (f : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_2053 B K H a) (ZMod p) (ec73929_6895_1_235 p ec_h0)) ↦ @Exists.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_2054 B K H a) (ZMod p) (ec73929_6895_1_235 p ec_h0)) fun (u : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_2054 B K H a) (ZMod p) (ec73929_6895_1_235 p ec_h0)) ↦ @OAI.NumberTheory.EffectiveVojta.Obstruction.HasAgreement (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_2054 B K H a) p (ec73929_6895_1_32 B K H a) ec_h0 (ec73929_6895_1_86 B) (ec73929_6895_1_46 B K H a) K (ec73929_6895_1_241 B K H a) x₀ F f u) h (ec73929_6895_1_2017 B K H a p ec_h0 g x₀ hx ne F I)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma correct {x₀ : a.Axis → ℤ} (hx : a.decode x₀ = a.z₀)
    (ne : (x₀ none : ZMod p) ≠ 0) (F : Finset (a.Axis → ℤ))
    (discrepancy : HasDiscrepancy p a.s B a.T H a.d a.L a.z₀ (F.image a.decode)) :
    ∃ f u : S, Obstruction.HasAgreement (B ^ 3) a.T K a.mult x₀ F f u := by
  exact (by rename_i ec_h0; exact (@Exists.casesOn Type (fun (I : Type) ↦ @Exists (Fintype I) fun (x : Fintype I) ↦ @Exists (@OAI.NumberTheory.ABC.Witt.WP (Option (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_2063 B K H a) (ZMod p) (ec73929_6895_1_2062 p ec_h0)) fun (V : @OAI.NumberTheory.ABC.Witt.WP (Option (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_2063 B K H a) (ZMod p) (ec73929_6895_1_2062 p ec_h0)) ↦ @Exists (@OAI.NumberTheory.ABC.Witt.WP (Option (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_2070 B K H a) (ZMod p) (ec73929_6895_1_2068 p ec_h0)) fun (W' : @OAI.NumberTheory.ABC.Witt.WP (Option (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_2070 B K H a) (ZMod p) (ec73929_6895_1_2068 p ec_h0)) ↦ @Exists (I → @OAI.NumberTheory.ABC.Witt.WP (Option (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_2076 B K H a) (ZMod p) (ec73929_6895_1_2074 p ec_h0)) fun (M : I → @OAI.NumberTheory.ABC.Witt.WP (Option (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_2076 B K H a) (ZMod p) (ec73929_6895_1_2074 p ec_h0)) ↦ @Exists (I → @OAI.NumberTheory.ABC.Witt.WP (Option (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_2082 B K H a) (ZMod p) (ec73929_6895_1_2080 p ec_h0)) fun (Y : I → @OAI.NumberTheory.ABC.Witt.WP (Option (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_2082 B K H a) (ZMod p) (ec73929_6895_1_2080 p ec_h0)) ↦ @Exists (I → @OAI.NumberTheory.ABC.Witt.WP (Option (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_2087 B K H a) (ZMod p) (ec73929_6895_1_2086 p ec_h0)) fun (Z : I → @OAI.NumberTheory.ABC.Witt.WP (Option (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_2087 B K H a) (ZMod p) (ec73929_6895_1_2086 p ec_h0)) ↦ And (@OAI.NumberTheory.ABC.Witt.Deg (Prod (Option (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_2093 B K H a))) (ZMod p) (ec73929_6895_1_2092 p ec_h0) (@ec73929_6895_1_47 B K H a (Option (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_2096 B K H a p)) V) (And (@OAI.NumberTheory.ABC.Witt.Deg (Prod (Option (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_2093 B K H a))) (ZMod p) (ec73929_6895_1_2092 p ec_h0) (@ec73929_6895_1_47 B K H a (Option (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_2096 B K H a p)) W') (And (∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg (Prod (Option (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_2093 B K H a))) (ZMod p) (ec73929_6895_1_2092 p ec_h0) (@ec73929_6895_1_47 B K H a (Option (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_2096 B K H a p)) (M i)) (And (∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg (Prod (Option (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_2093 B K H a))) (ZMod p) (ec73929_6895_1_2092 p ec_h0) (@ec73929_6895_1_47 B K H a (Option (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_2096 B K H a p)) (Y i)) (And (∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg (Prod (Option (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_2093 B K H a))) (ZMod p) (ec73929_6895_1_2092 p ec_h0) (@ec73929_6895_1_47 B K H a (Option (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (ec73929_6895_1_49 B (ec73929_6895_1_2096 B K H a p)) (Z i)) (And (@OAI.NumberTheory.ABC.Witt.Deg (Prod (Option (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_2093 B K H a))) (ZMod p) (ec73929_6895_1_2092 p ec_h0) (@OAI.NumberTheory.ABC.Witt.scaledWt (ec73929_6895_1_2093 B K H a) (Option (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p (ec73929_6895_1_2094 B K H a)) (ec73929_6895_1_49 (ec73929_6895_1_128 B K H a) (ec73929_6895_1_2096 B K H a p)) V) (And (∀ (i : I), @OAI.NumberTheory.ABC.Witt.Deg (Prod (Option (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_2093 B K H a))) (ZMod p) (ec73929_6895_1_2092 p ec_h0) (@OAI.NumberTheory.ABC.Witt.scaledWt (ec73929_6895_1_2093 B K H a) (Option (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p (ec73929_6895_1_2094 B K H a)) (ec73929_6895_1_49 (ec73929_6895_1_50 (ec73929_6895_1_2094 B K H a (ec73929_6895_1_63 B K H a)) (ec73929_6895_1_83 B)) (ec73929_6895_1_2096 B K H a p)) (Y i)) (And (@Ne (ZMod p) (ec73929_6895_1_215 B K H a p ec_h0 V) (ec73929_6895_1_122 p ec_h0)) (∀ (z : Option (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int), @Membership.mem (Option (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int) (Finset (Option (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int)) (@SetLike.instMembership (Finset (Option (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int)) (Option (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int) (@Finset.instSetLike (Option (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int))) (ec73929_6895_1_174 B K H a F) z → And (@OAI.NumberTheory.ABC.Witt.Jet p (ec73929_6895_1_2093 B K H a) (Option (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ZMod p) (ZMod.commRing p) ec_h0 (ec73929_6895_1_2097 B K H a p ec_h0 z) (ec73929_6895_1_2095 B K H a p) V (ec73929_6895_1_199 B K H a p ec_h0 (ec73929_6895_1_217 B K H a p ec_h0 W') (@Finset.sum I (@OAI.NumberTheory.ABC.Witt.WP (Option (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_2093 B K H a) (ZMod p) (ec73929_6895_1_2092 p ec_h0)) (ec73929_6895_1_134 B K H a p ec_h0) (@Finset.univ I x) fun (i : I) ↦ ec73929_6895_1_195 B K H a p ec_h0 (M i) (Y i)))) (∀ (i : I), @OAI.NumberTheory.ABC.Witt.Jet p (ec73929_6895_1_2093 B K H a) (Option (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ZMod p) (ZMod.commRing p) ec_h0 (ec73929_6895_1_2097 B K H a p ec_h0 z) (ec73929_6895_1_2095 B K H a p) (Y i) (ec73929_6895_1_198 B K H a p ec_h0 (Z i)))))))))))) (fun (x : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.HasDiscrepancy (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) p (ec73929_6895_1_39 B K H a) ec_h0 (ec73929_6895_1_32 B K H a) B (ec73929_6895_1_46 B K H a) H (ec73929_6895_1_40 B K H a) (ec73929_6895_1_41 B K H a) (ec73929_6895_1_43 B K H a) (ec73929_6895_1_174 B K H a F)) ↦ @Exists (@OAI.NumberTheory.ABC.Witt.WP (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_2098 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) fun (f : @OAI.NumberTheory.ABC.Witt.WP (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_2098 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) ↦ @Exists (@OAI.NumberTheory.ABC.Witt.WP (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_2099 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) fun (u : @OAI.NumberTheory.ABC.Witt.WP (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_2099 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) ↦ @OAI.NumberTheory.EffectiveVojta.Obstruction.HasAgreement (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_2099 B K H a) p (ec73929_6895_1_32 B K H a) ec_h0 (ec73929_6895_1_86 B) (ec73929_6895_1_46 B K H a) K (ec73929_6895_1_36 B K H a) x₀ F f u) discrepancy (ec73929_6895_1_2055 B K H a p ec_h0 g x₀ hx ne F)))

end Augmented

/-- Digit encoding and correction yield jet agreement. -/
theorem nonempty_jetAgreement (g : Scale B K H) (a : Augmented B K H) : Nonempty Obstruction.JetAgreement := by
  obtain ⟨x, hx, small⟩ := a.target g
  have val := a.value_mult hx
  have one := g.oneB.trans g.cube
  refine ⟨{
    C := B ^ 3
    d := a.T
    K := K
    H := H
    hC := g.hB.trans g.cube
    hd := (div_le_one_of_le₀ one (zero_le_one.trans one)).trans a.hT
    hd' := a.hT'.trans g.cube
    hK := g.hK
    hH := g.hH
    s := a.s
    hs := a.hs
    hs' := a.hs'.trans g.cube
    σ := a.Axis
    card := a.card_axis g
    label := a.label ∘ a.decode
    z₀ := x
    good := show a.label (a.decode x) from hx.symm ▸ a.good
    small := small
    e := a.e
    e_ne := a.e_ne
    e_le := a.e_le.trans (Real.exp_monotone (mul_le_mul_of_nonneg_right g.cube g.Hpos.le))
    lift := a.lift_digits g hx
    m₀ := a.mult
    degree := a.degree_mult g
    norm := a.norm_mult g
    value := by rw [val, Real.log_exp]
    nonvanishing := ?_
    agree := ?_
  }⟩
  · exact_mod_cast (abs_pos.mp (val.symm ▸ Real.exp_pos _))
  · intro F hF
    have good : ∀ z ∈ F.image a.decode, a.label z := by
      intro z hz
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
      exact hF w hw
    have ne : x none ≠ 0 := by
      rw [← a.decode_none x, hx]
      exact_mod_cast a.base_pos.ne'
    refine ((a.jets _ good).and_eventually (eventually_cast_ne ne)).mono ?_
    rintro p ⟨⟨inst, discrepancy⟩, hp⟩
    exact ⟨inst, a.correct g hx hp F discrepancy⟩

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

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
/-- Construct the augmented target by short rows. -/
theorem target : Nonempty (Target S B K) := by
  exact (@Exists.casesOn Int (fun (θ : Int) ↦ @Exists Nat fun (L : Nat) ↦ @Exists Real fun (T : Real) ↦ And (@Membership.mem Real (Set Real) (@Set.instMembership Real) (@Set.Icc Real Real.instPreorder (ec27162_8072_1_788 H K) (ec27162_8072_1_1544 H K)) (ec27162_8072_1_74 θ)) (And (@LE.le Real Real.instLE (ec27162_8072_1_86 L) (ec27162_8072_1_549 B K)) (And (@LE.le Real Real.instLE (ec27162_8072_1_1322 B) T) (And (@LE.le Real Real.instLE T B) (@Eq Real (ec27162_8072_1_132 (ec27162_8072_1_74 (ec27162_8072_1_303 (ec27162_8072_1_773 θ L) (ec27162_8072_1_930 A D κ H c S)))) (Real.exp (ec27162_8072_1_342 T H))))))) (fun (x : @Exists Int fun (θ : Int) ↦ @Exists Nat fun (L : Nat) ↦ @Exists Real fun (T : Real) ↦ And (@Membership.mem Real (Set Real) (@Set.instMembership Real) (@Set.Icc Real Real.instPreorder (ec27162_8072_1_788 H K) (ec27162_8072_1_1544 H K)) (ec27162_8072_1_74 θ)) (And (@LE.le Real Real.instLE (ec27162_8072_1_86 L) (ec27162_8072_1_549 B K)) (And (@LE.le Real Real.instLE (ec27162_8072_1_1322 B) T) (And (@LE.le Real Real.instLE T B) (@Eq Real (ec27162_8072_1_132 (ec27162_8072_1_74 (ec27162_8072_1_303 (ec27162_8072_1_773 θ L) (ec27162_8072_1_930 A D κ H c S)))) (Real.exp (ec27162_8072_1_342 T H))))))) ↦ Nonempty (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Target A D κ H c S B K)) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.modulus A D κ H c B K S g) (ec27162_8072_1_7750 A D κ H c B K S g))

/-! ## Lift -/

omit g in
theorem ec27162_10641_1_1029 :
    ∀ (B K J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3689348814741910326400) ec27162_10641_1_282 (ec27162_10641_1_878 B K J)) (ec27162_10641_1_234 B J) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_10641_1_282 ec27162_10641_1_231) :=
  fun (B K J : Real) ↦ ec27162_10641_1_886 B K J ec27162_10641_1_231 (ec27162_10641_1_234 B J) (ec27162_10641_1_851 B K J) (ec27162_10641_1_1021 B K J)

omit g in
theorem ec27162_10641_1_1289 :
    ∀ (B K J : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 131071000098303900) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 131071000098303900) ec27162_10641_1_363 (ec27162_10641_1_935 B K J) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 131071000098303900) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 131071000098303900) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 131071000098303900) ec27162_10641_1_363 (ec27162_10641_1_935 B K J)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_10641_1_363 d) :=
  fun (B K J : Real) ↦ ec27162_10641_1_943 B K J

omit g in
theorem ec27162_10641_1_1290 :
    ∀ (B K J : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3689348814741910326400) ec27162_10641_1_282 (ec27162_10641_1_878 B K J) ec27162_10641_1_231 (ec27162_10641_1_851 B K J) :=
  fun (B K J : Real) ↦ ec27162_10641_1_1028 B K J

omit g in
theorem ec27162_10641_1_1291 :
    ∀ (B K J : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3689348814741910326400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3689348814741910326400) ec27162_10641_1_282 (ec27162_10641_1_878 B K J) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3689348814741910326400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3689348814741910326400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3689348814741910326400) ec27162_10641_1_282 (ec27162_10641_1_878 B K J)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_10641_1_282 d) :=
  fun (B K J : Real) ↦ ec27162_10641_1_886 B K J

omit g in
theorem ec27162_10641_1_1292 :
    ∀ (B K J : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3689348814741910326400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3689348814741910326400) ec27162_10641_1_282 (ec27162_10641_1_878 B K J) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3689348814741910326400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3689348814741910326400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3689348814741910326400) ec27162_10641_1_282 (ec27162_10641_1_878 B K J)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_10641_1_282 d) :=
  fun (B K J : Real) ↦ ec27162_10641_1_885 B K J

omit g in
theorem ec27162_10641_1_1296 :
    ∀ (B K J : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_942 B K J) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_942 B K J) (Nat.mul (Nat.succ n) k) s :=
  fun (B K J : Real) ↦ ec27162_10641_1_951 B K J

omit g in
theorem ec27162_10641_1_1298 :
    ∀ (B K J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3689348814741910326400) ec27162_10641_1_282 (ec27162_10641_1_878 B K J)) (ec27162_10641_1_234 B J) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_10641_1_282 ec27162_10641_1_231) :=
  fun (B K J : Real) ↦ ec27162_10641_1_1029 B K J

omit g in
@[reducible] noncomputable def ec27162_10641_1_1308 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) (nat_lit 1)) :=
  fun (B J : Real) ↦ ec27162_10641_1_477 B J

omit g in
@[reducible] noncomputable def ec27162_10641_1_1313 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)) :=
  fun (B J : Real) ↦ ec27162_10641_1_483 B J

omit g in
@[reducible] noncomputable def ec27162_10641_1_1328 :
    Real → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) ec27162_10641_1_17) :=
  fun (B J : Real) (L : Nat) ↦ ec27162_10641_1_774 B J L

omit g in
@[reducible] noncomputable def ec27162_10641_1_1329 :
    Real → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec27162_10641_1_26) :=
  fun (B J : Real) (L : Nat) ↦ ec27162_10641_1_770 B J L

omit g in
theorem ec27162_10641_1_1335 :
    ∀ (B K J : Real) (L d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec27162_10641_1_158 (ec27162_10641_1_906 B K J L) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec27162_10641_1_158 (ec27162_10641_1_906 B K J L)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_10641_1_158 d) :=
  fun (B K J : Real) (L : Nat) ↦ ec27162_10641_1_917 B K J L

omit g in
theorem ec27162_10641_1_1342 :
    ∀ (B K J : Real) (L d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec27162_10641_1_148 (ec27162_10641_1_905 B K J L) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28) ec27162_10641_1_148 (ec27162_10641_1_905 B K J L)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_10641_1_148 d) :=
  fun (B K J : Real) (L : Nat) ↦ ec27162_10641_1_909 B K J L

omit g in
theorem ec27162_10641_1_1344 :
    ∀ (B K J : Real) (L k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_1003 B K J L) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_1003 B K J L) (Nat.mul (Nat.succ n) k) s :=
  fun (B K J : Real) (L : Nat) ↦ ec27162_10641_1_1008 B K J L

omit g in
theorem ec27162_10641_1_1345 :
    ∀ (B K J : Real) (L : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec27162_10641_1_148 (ec27162_10641_1_905 B K J L) ec27162_10641_1_17 (ec27162_10641_1_477 B J) :=
  fun (B K J : Real) (L : Nat) ↦ ec27162_10641_1_1036 B K J L

omit g in
theorem ec27162_10641_1_1347 :
    ∀ (B K J : Real) (L d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec27162_10641_1_148 (ec27162_10641_1_905 B K J L) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28) ec27162_10641_1_148 (ec27162_10641_1_905 B K J L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_10641_1_148 d) :=
  fun (B K J : Real) (L : Nat) ↦ ec27162_10641_1_915 B K J L

omit g in
@[reducible] noncomputable def ec27162_10641_1_1348 :
    Real → Real → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec27162_10641_1_77) :=
  fun (B K J : Real) (L : Nat) ↦ ec27162_10641_1_837 B K J L

omit g in
theorem ec27162_10641_1_1351 :
    ∀ (B K J : Real) (L k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_986 B K J L) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_986 B K J L) (Nat.mul (Nat.succ n) k) s :=
  fun (B K J : Real) (L : Nat) ↦ ec27162_10641_1_997 B K J L

omit g in
theorem ec27162_10641_1_1352 :
    ∀ (B K J : Real) (L d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec27162_10641_1_158 (ec27162_10641_1_906 B K J L) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec27162_10641_1_158 (ec27162_10641_1_906 B K J L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_10641_1_158 d) :=
  fun (B K J : Real) (L : Nat) ↦ ec27162_10641_1_916 B K J L

omit g in
theorem ec27162_10641_1_1353 :
    ∀ (B K J : Real) (L k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_1003 B K J L) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_1003 B K J L) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_1003 B K J L) (Nat.add k l) (Bool.or s t) :=
  fun (B K J : Real) (L : Nat) ↦ ec27162_10641_1_1013 B K J L

omit g in
@[reducible] noncomputable def ec27162_10641_1_1357 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) (nat_lit 1)) :=
  fun (B J : Real) ↦ ec27162_10641_1_1308 B J

omit g in
@[reducible] noncomputable def ec27162_10641_1_1364 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)) :=
  fun (B J : Real) ↦ ec27162_10641_1_1313 B J

omit g in
@[reducible] noncomputable def ec27162_10641_1_1373 :
    Real → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec27162_10641_1_26) :=
  fun (B J : Real) (L : Nat) ↦ ec27162_10641_1_1329 B J L

omit g in
@[reducible] noncomputable def ec27162_10641_1_1379 :
    Real → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) ec27162_10641_1_17) :=
  fun (B J : Real) (L : Nat) ↦ ec27162_10641_1_1328 B J L

omit g in
@[reducible] noncomputable def ec27162_10641_1_1384 :
    Real → Real → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec27162_10641_1_77) :=
  fun (B K J : Real) (L : Nat) ↦ ec27162_10641_1_1348 B K J L

omit g in
theorem ec27162_10641_1_1385 :
    ∀ (B K J : Real) (L : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec27162_10641_1_158 (ec27162_10641_1_906 B K J L) ec27162_10641_1_77 (ec27162_10641_1_770 B J L) :=
  fun (B K J : Real) (L : Nat) ↦ ec27162_10641_1_1337 B K J L

omit g in
theorem ec27162_10641_1_1387 :
    ∀ (B K J : Real) (L d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec27162_10641_1_158 (ec27162_10641_1_906 B K J L) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec27162_10641_1_158 (ec27162_10641_1_906 B K J L)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_10641_1_158 d) :=
  fun (B K J : Real) (L : Nat) ↦ ec27162_10641_1_1335 B K J L

omit g in
theorem ec27162_10641_1_1388 :
    ∀ (B K J : Real) (L k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_1003 B K J L) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_1003 B K J L) (Nat.mul (Nat.succ n) k) s :=
  fun (B K J : Real) (L : Nat) ↦ ec27162_10641_1_1344 B K J L

omit g in
theorem ec27162_10641_1_1389 :
    ∀ (B K J : Real) (L d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec27162_10641_1_158 (ec27162_10641_1_906 B K J L) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec27162_10641_1_158 (ec27162_10641_1_906 B K J L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_10641_1_158 d) :=
  fun (B K J : Real) (L : Nat) ↦ ec27162_10641_1_1352 B K J L

omit g in
theorem ec27162_10641_1_1390 :
    ∀ (B K J : Real) (L : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec27162_10641_1_148 (ec27162_10641_1_905 B K J L) ec27162_10641_1_17 (ec27162_10641_1_477 B J) :=
  fun (B K J : Real) (L : Nat) ↦ ec27162_10641_1_1345 B K J L

omit g in
theorem ec27162_10641_1_1395 :
    ∀ (B K J : Real) (L d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec27162_10641_1_148 (ec27162_10641_1_905 B K J L) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28) ec27162_10641_1_148 (ec27162_10641_1_905 B K J L)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_10641_1_148 d) :=
  fun (B K J : Real) (L : Nat) ↦ ec27162_10641_1_1342 B K J L

omit g in
theorem ec27162_10641_1_1396 :
    ∀ (B K J : Real) (L d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec27162_10641_1_148 (ec27162_10641_1_905 B K J L) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28) ec27162_10641_1_148 (ec27162_10641_1_905 B K J L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_10641_1_148 d) :=
  fun (B K J : Real) (L : Nat) ↦ ec27162_10641_1_1347 B K J L

omit g in
theorem ec27162_10641_1_1397 :
    ∀ (B K J : Real) (L k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_986 B K J L) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_986 B K J L) (Nat.mul (Nat.succ n) k) s :=
  fun (B K J : Real) (L : Nat) ↦ ec27162_10641_1_1351 B K J L

omit g in
theorem ec27162_10641_1_1406 :
    ∀ (B K J : Real) (L k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_1003 B K J L) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_1003 B K J L) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_1003 B K J L) (Nat.add k l) (Bool.or s t) :=
  fun (B K J : Real) (L : Nat) ↦ ec27162_10641_1_1353 B K J L

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_SingleTargetGluing
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Single-target gluing

We choose the scales explicitly so the short-row construction and subsequent
correction turn any seed into a witness of `Obstruction.JetAgreement`.
-/

namespace OAI.NumberTheory.EffectiveVojta.Jacobian
open Gluing
open Real (exp)

@[reducible] noncomputable def ec30303_784_1_3 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2621320001834996) (nat_lit 1)

@[reducible] noncomputable def ec30303_784_1_5 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)

@[reducible] noncomputable def ec30303_784_1_9 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2621440001572872) (nat_lit 1)

@[reducible] noncomputable def ec30303_784_1_15 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec30303_784_1_5

@[reducible] noncomputable def ec30303_784_1_20 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2621440001572872) ec30303_784_1_9

@[reducible] noncomputable def ec30303_784_1_23 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2621320001834996) ec30303_784_1_3

@[reducible] noncomputable def ec30303_784_1_28 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec30303_784_1_15

@[reducible] noncomputable def ec30303_784_1_29 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec30303_784_1_15

@[reducible] noncomputable def ec30303_784_1_31 :
    Nat :=
  ec30303_784_1_29 (nat_lit 1)

@[reducible] noncomputable def ec30303_784_1_32 :
    Nat :=
  ec30303_784_1_28 (nat_lit 1)

@[reducible] noncomputable def ec30303_784_1_33 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2621320001834996) ec30303_784_1_23 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2621320001834996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2621320001834996) ec30303_784_1_23) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2621320001834996) ec30303_784_1_23

@[reducible] noncomputable def ec30303_784_1_34 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2621320001834996) ec30303_784_1_23

@[reducible] noncomputable def ec30303_784_1_35 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2621440001572872) ec30303_784_1_20 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2621440001572872) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2621440001572872) ec30303_784_1_20) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2621440001572872) ec30303_784_1_20

@[reducible] noncomputable def ec30303_784_1_39 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2621440001572872) ec30303_784_1_20

@[reducible] noncomputable def ec30303_784_1_51 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2621440001572872) ec30303_784_1_39

@[reducible] noncomputable def ec30303_784_1_52 :
    Nat :=
  Nat.add (nat_lit 0) ec30303_784_1_31

@[reducible] noncomputable def ec30303_784_1_53 :
    Nat :=
  ec30303_784_1_29 ec30303_784_1_5

@[reducible] noncomputable def ec30303_784_1_54 :
    Nat :=
  Nat.mul (nat_lit 10000000000) ec30303_784_1_32

@[reducible] noncomputable def ec30303_784_1_55 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2621320001834996) ec30303_784_1_34

@[reducible] noncomputable def ec30303_784_1_56 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2621320001834996) ec30303_784_1_34 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2621320001834996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2621320001834996) ec30303_784_1_34) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2621320001834996) ec30303_784_1_34

@[reducible] noncomputable def ec30303_784_1_57 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2621440001572872) ec30303_784_1_39 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2621440001572872) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2621440001572872) ec30303_784_1_39) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2621440001572872) ec30303_784_1_39

@[reducible] noncomputable def ec30303_784_1_60 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2621440001572872) ec30303_784_1_51 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2621440001572872) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2621440001572872) ec30303_784_1_51) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2621440001572872) ec30303_784_1_51

@[reducible] noncomputable def ec30303_784_1_61 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2621320001834996) ec30303_784_1_55

@[reducible] noncomputable def ec30303_784_1_62 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2621440001572872) ec30303_784_1_51

@[reducible] noncomputable def ec30303_784_1_63 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) (nat_lit 1) ec30303_784_1_27 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004))

@[reducible] noncomputable def ec30303_784_1_66 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2621320001834996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2621320001834996) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2621320001834996) (nat_lit 1) ec30303_784_1_27 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2621320001834996))

@[reducible] noncomputable def ec30303_784_1_67 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2621320001834996) ec30303_784_1_55 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2621320001834996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2621320001834996) ec30303_784_1_55) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2621320001834996) ec30303_784_1_55

@[reducible] noncomputable def ec30303_784_1_68 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2621440001572872) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2621440001572872) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2621440001572872) (nat_lit 1) ec30303_784_1_27 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2621440001572872))

@[reducible] noncomputable def ec30303_784_1_70 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9999999999)) ec30303_784_1_52

@[reducible] noncomputable def ec30303_784_1_71 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2621320001834996) ec30303_784_1_61 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2621320001834996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2621320001834996) ec30303_784_1_61) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2621320001834996) ec30303_784_1_61

@[reducible] noncomputable def ec30303_784_1_72 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2621320001834996) ec30303_784_1_61

@[reducible] noncomputable def ec30303_784_1_73 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2621440001572872) ec30303_784_1_62

@[reducible] noncomputable def ec30303_784_1_74 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2621440001572872) ec30303_784_1_62 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2621440001572872) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2621440001572872) ec30303_784_1_62) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2621440001572872) ec30303_784_1_62

@[reducible] noncomputable def ec30303_784_1_76 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec30303_784_1_72

@[reducible] noncomputable def ec30303_784_1_77 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec30303_784_1_72

theorem ec30303_784_1_79 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2621320001834996) ec30303_784_1_72), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2621320001834996) ec30303_784_1_72 s ec30303_784_1_72 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 2621320001834996) ec30303_784_1_72

@[reducible] noncomputable def ec30303_784_1_80 :
    Nat :=
  ec30303_784_1_76 (nat_lit 1)

@[reducible] noncomputable def ec30303_784_1_81 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2621440001572872) ec30303_784_1_73 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2621440001572872) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2621440001572872) ec30303_784_1_73) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2621440001572872) ec30303_784_1_73

theorem ec30303_784_1_82 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2621320001834996) ec30303_784_1_72) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2621320001834996) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2621320001834996) ec30303_784_1_72 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2621320001834996) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2621320001834996) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2621320001834996) ec30303_784_1_72 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec30303_784_1_72 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 2621320001834996) ec30303_784_1_72

@[reducible] noncomputable def ec30303_784_1_83 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2621440001572872) ec30303_784_1_73

theorem ec30303_784_1_85 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2621320001834996) ec30303_784_1_72) (k : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2621320001834996) ec30303_784_1_72 slots) k Bool.true → @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 2621320001834996) ec30303_784_1_72 k) Bool.true → False :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 2621320001834996) ec30303_784_1_72

theorem ec30303_784_1_86 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2621320001834996) ec30303_784_1_72) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2621320001834996) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2621320001834996) ec30303_784_1_72 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2621320001834996) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2621320001834996) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2621320001834996) ec30303_784_1_72 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec30303_784_1_72 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 2621320001834996) ec30303_784_1_72

theorem ec30303_784_1_87 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2621320001834996) ec30303_784_1_72) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2621320001834996) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2621320001834996) ec30303_784_1_72 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2621320001834996) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2621320001834996) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2621320001834996) ec30303_784_1_72 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 2621320001834996) ec30303_784_1_72

@[reducible] noncomputable def ec30303_784_1_88 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2621320001834996) ec30303_784_1_72 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2621320001834996) ec30303_784_1_72

@[reducible] noncomputable def ec30303_784_1_89 :
    Nat :=
  ec30303_784_1_77 (nat_lit 1)

@[reducible] noncomputable def ec30303_784_1_90 :
    Nat :=
  ec30303_784_1_76 ec30303_784_1_3

@[reducible] noncomputable def ec30303_784_1_91 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec30303_784_1_89

@[reducible] noncomputable def ec30303_784_1_92 :
    Nat :=
  ec30303_784_1_77 ec30303_784_1_3

@[reducible] noncomputable def ec30303_784_1_93 :
    Nat :=
  Nat.mul (nat_lit 10000000000) ec30303_784_1_80

@[reducible] noncomputable def ec30303_784_1_94 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2621440001572872) ec30303_784_1_83

@[reducible] noncomputable def ec30303_784_1_95 :
    Nat :=
  Nat.add (nat_lit 0) ec30303_784_1_89

@[reducible] noncomputable def ec30303_784_1_97 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2621440001572872) ec30303_784_1_83 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2621440001572872) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2621440001572872) ec30303_784_1_83) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2621440001572872) ec30303_784_1_83

@[reducible] noncomputable def ec30303_784_1_100 :
    Nat :=
  ec30303_784_1_77 ec30303_784_1_23

@[reducible] noncomputable def ec30303_784_1_101 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2621440001572872) ec30303_784_1_94

@[reducible] noncomputable def ec30303_784_1_102 :
    Nat :=
  ec30303_784_1_76 ec30303_784_1_23

@[reducible] noncomputable def ec30303_784_1_103 :
    Nat :=
  Nat.add ec30303_784_1_54 ec30303_784_1_53

@[reducible] noncomputable def ec30303_784_1_104 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2621440001572872) ec30303_784_1_94 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2621440001572872) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2621440001572872) ec30303_784_1_94) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2621440001572872) ec30303_784_1_94

@[reducible] noncomputable def ec30303_784_1_105 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec30303_784_1_101

@[reducible] noncomputable def ec30303_784_1_107 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 655329996854271)) ec30303_784_1_95

@[reducible] noncomputable def ec30303_784_1_108 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec30303_784_1_101

theorem ec30303_784_1_109 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2621440001572872) ec30303_784_1_101) (k : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2621440001572872) ec30303_784_1_101 slots) k Bool.true → @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 2621440001572872) ec30303_784_1_101 k) Bool.true → False :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 2621440001572872) ec30303_784_1_101

@[reducible] noncomputable def ec30303_784_1_110 :
    Nat :=
  ec30303_784_1_105 (nat_lit 1)

@[reducible] noncomputable def ec30303_784_1_111 :
    Nat :=
  ec30303_784_1_77 ec30303_784_1_34

theorem ec30303_784_1_112 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2621440001572872) ec30303_784_1_101) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2621440001572872) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2621440001572872) ec30303_784_1_101 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2621440001572872) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2621440001572872) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2621440001572872) ec30303_784_1_101 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec30303_784_1_101 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 2621440001572872) ec30303_784_1_101

@[reducible] noncomputable def ec30303_784_1_113 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2621440001572872) ec30303_784_1_101 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2621440001572872) ec30303_784_1_101

theorem ec30303_784_1_114 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2621440001572872) ec30303_784_1_101) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2621440001572872) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2621440001572872) ec30303_784_1_101 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2621440001572872) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2621440001572872) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2621440001572872) ec30303_784_1_101 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec30303_784_1_101 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 2621440001572872) ec30303_784_1_101

theorem ec30303_784_1_115 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2621440001572872) ec30303_784_1_101), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2621440001572872) ec30303_784_1_101 s ec30303_784_1_101 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 2621440001572872) ec30303_784_1_101

theorem ec30303_784_1_116 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2621440001572872) ec30303_784_1_101) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2621440001572872) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2621440001572872) ec30303_784_1_101 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2621440001572872) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2621440001572872) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2621440001572872) ec30303_784_1_101 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 2621440001572872) ec30303_784_1_101

@[reducible] noncomputable def ec30303_784_1_117 :
    Nat :=
  ec30303_784_1_76 ec30303_784_1_34

@[reducible] noncomputable def ec30303_784_1_118 :
    Nat :=
  ec30303_784_1_108 (nat_lit 1)

@[reducible] noncomputable def ec30303_784_1_121 :
    Nat :=
  ec30303_784_1_76 ec30303_784_1_55

@[reducible] noncomputable def ec30303_784_1_122 :
    Nat :=
  ec30303_784_1_108 ec30303_784_1_9

@[reducible] noncomputable def ec30303_784_1_123 :
    Nat :=
  ec30303_784_1_77 ec30303_784_1_55

@[reducible] noncomputable def ec30303_784_1_124 :
    Nat :=
  Nat.add (nat_lit 0) ec30303_784_1_118

@[reducible] noncomputable def ec30303_784_1_125 :
    Nat :=
  Nat.mul (nat_lit 10000000000) ec30303_784_1_110

@[reducible] noncomputable def ec30303_784_1_126 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec30303_784_1_118

@[reducible] noncomputable def ec30303_784_1_127 :
    Nat :=
  ec30303_784_1_105 ec30303_784_1_9

@[reducible] noncomputable def ec30303_784_1_128 :
    Nat :=
  ec30303_784_1_77 ec30303_784_1_61

@[reducible] noncomputable def ec30303_784_1_130 :
    Nat :=
  ec30303_784_1_108 ec30303_784_1_20

@[reducible] noncomputable def ec30303_784_1_131 :
    Nat :=
  ec30303_784_1_105 ec30303_784_1_20

@[reducible] noncomputable def ec30303_784_1_133 :
    Nat :=
  ec30303_784_1_76 ec30303_784_1_61

@[reducible] noncomputable def ec30303_784_1_135 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 655359999016859)) ec30303_784_1_124

@[reducible] noncomputable def ec30303_784_1_136 :
    Nat :=
  Nat.mul (nat_lit 65536) ec30303_784_1_133

@[reducible] noncomputable def ec30303_784_1_137 :
    Nat :=
  ec30303_784_1_105 ec30303_784_1_39

@[reducible] noncomputable def ec30303_784_1_138 :
    Nat :=
  ec30303_784_1_108 ec30303_784_1_39

@[reducible] noncomputable def ec30303_784_1_139 :
    Nat :=
  Nat.mul (nat_lit 3) ec30303_784_1_128

@[reducible] noncomputable def ec30303_784_1_141 :
    Nat :=
  ec30303_784_1_108 ec30303_784_1_51

@[reducible] noncomputable def ec30303_784_1_143 :
    Nat :=
  ec30303_784_1_105 ec30303_784_1_51

@[reducible] noncomputable def ec30303_784_1_144 :
    Nat :=
  ec30303_784_1_108 ec30303_784_1_62

@[reducible] noncomputable def ec30303_784_1_145 :
    Nat :=
  ec30303_784_1_105 ec30303_784_1_62

@[reducible] noncomputable def ec30303_784_1_147 :
    Nat :=
  ec30303_784_1_105 ec30303_784_1_73

@[reducible] noncomputable def ec30303_784_1_148 :
    Nat :=
  ec30303_784_1_108 ec30303_784_1_73

@[reducible] noncomputable def ec30303_784_1_149 :
    Nat :=
  ec30303_784_1_105 ec30303_784_1_83

@[reducible] noncomputable def ec30303_784_1_150 :
    Nat :=
  ec30303_784_1_108 ec30303_784_1_83

@[reducible] noncomputable def ec30303_784_1_151 :
    Nat :=
  Nat.mul (nat_lit 100) ec30303_784_1_148

@[reducible] noncomputable def ec30303_784_1_152 :
    Nat :=
  Nat.add ec30303_784_1_93 ec30303_784_1_92

@[reducible] noncomputable def ec30303_784_1_154 :
    Nat :=
  ec30303_784_1_108 ec30303_784_1_94

@[reducible] noncomputable def ec30303_784_1_155 :
    Nat :=
  Nat.add ec30303_784_1_100 ec30303_784_1_91

@[reducible] noncomputable def ec30303_784_1_156 :
    Nat :=
  Nat.mul (nat_lit 65536) ec30303_784_1_149

@[reducible] noncomputable def ec30303_784_1_157 :
    Nat :=
  ec30303_784_1_105 ec30303_784_1_94

@[reducible] noncomputable def ec30303_784_1_159 :
    Nat :=
  Nat.add ec30303_784_1_90 ec30303_784_1_100

@[reducible] noncomputable def ec30303_784_1_160 :
    Nat :=
  ec30303_784_1_1 ec30303_784_1_152

@[reducible] noncomputable def ec30303_784_1_162 :
    Nat :=
  ec30303_784_1_1 ec30303_784_1_159

@[reducible] noncomputable def ec30303_784_1_163 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2621440001572872) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2621440001572872) ec30303_784_1_9) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2621440001572872) ec30303_784_1_9 ec30303_784_1_134 ec30303_784_1_68

@[reducible] noncomputable def ec30303_784_1_164 :
    Nat :=
  Nat.add ec30303_784_1_102 ec30303_784_1_111

@[reducible] noncomputable def ec30303_784_1_165 :
    Nat :=
  ec30303_784_1_7 ec30303_784_1_164

@[reducible] noncomputable def ec30303_784_1_166 :
    Nat :=
  Nat.add ec30303_784_1_117 ec30303_784_1_123

@[reducible] noncomputable def ec30303_784_1_167 :
    Nat :=
  Nat.add ec30303_784_1_125 ec30303_784_1_122

@[reducible] noncomputable def ec30303_784_1_168 :
    Nat :=
  ec30303_784_1_7 ec30303_784_1_166

@[reducible] noncomputable def ec30303_784_1_169 :
    Nat :=
  Nat.add ec30303_784_1_127 ec30303_784_1_130

@[reducible] noncomputable def ec30303_784_1_170 :
    Nat :=
  Nat.add ec30303_784_1_110 ec30303_784_1_138

@[reducible] noncomputable def ec30303_784_1_171 :
    Nat :=
  ec30303_784_1_7 ec30303_784_1_167

@[reducible] noncomputable def ec30303_784_1_172 :
    Nat :=
  Nat.add ec30303_784_1_121 ec30303_784_1_139

@[reducible] noncomputable def ec30303_784_1_173 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec30303_784_1_5) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) ec30303_784_1_5 ec30303_784_1_153 ec30303_784_1_63

@[reducible] noncomputable def ec30303_784_1_174 :
    Nat :=
  ec30303_784_1_7 ec30303_784_1_169

@[reducible] noncomputable def ec30303_784_1_175 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 65435)) ec30303_784_1_170

@[reducible] noncomputable def ec30303_784_1_176 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2621320001834996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2621320001834996) ec30303_784_1_3) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2621320001834996) ec30303_784_1_3 ec30303_784_1_153 ec30303_784_1_66

@[reducible] noncomputable def ec30303_784_1_177 :
    Nat :=
  Nat.add ec30303_784_1_141 ec30303_784_1_126

@[reducible] noncomputable def ec30303_784_1_178 :
    Nat :=
  Nat.add ec30303_784_1_131 ec30303_784_1_137

@[reducible] noncomputable def ec30303_784_1_180 :
    Nat :=
  ec30303_784_1_7 ec30303_784_1_172

theorem ec30303_784_1_181 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec30303_784_1_15 ec30303_784_1_173 ec30303_784_1_15 ec30303_784_1_173 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 40000000004) ec30303_784_1_15 ec30303_784_1_173

theorem ec30303_784_1_182 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec30303_784_1_15 ec30303_784_1_173 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec30303_784_1_15 ec30303_784_1_173) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec30303_784_1_15 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 40000000004) ec30303_784_1_15 ec30303_784_1_173

@[reducible] noncomputable def ec30303_784_1_183 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec30303_784_1_15 ec30303_784_1_173

theorem ec30303_784_1_184 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec30303_784_1_15 ec30303_784_1_173 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec30303_784_1_15 ec30303_784_1_173) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec30303_784_1_15 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 40000000004) ec30303_784_1_15 ec30303_784_1_173

@[reducible] noncomputable def ec30303_784_1_185 :
    Nat :=
  Nat.add ec30303_784_1_107 ec30303_784_1_162

@[reducible] noncomputable def ec30303_784_1_186 :
    Nat :=
  Nat.add ec30303_784_1_143 ec30303_784_1_144

@[reducible] noncomputable def ec30303_784_1_187 :
    Nat :=
  Nat.add ec30303_784_1_147 ec30303_784_1_138

@[reducible] noncomputable def ec30303_784_1_188 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 99)) ec30303_784_1_187

@[reducible] noncomputable def ec30303_784_1_189 :
    Nat :=
  Nat.add ec30303_784_1_136 ec30303_784_1_155

@[reducible] noncomputable def ec30303_784_1_190 :
    Nat :=
  Nat.add ec30303_784_1_145 ec30303_784_1_151

@[reducible] noncomputable def ec30303_784_1_191 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2)) ec30303_784_1_189

@[reducible] noncomputable def ec30303_784_1_194 :
    Nat :=
  Nat.add ec30303_784_1_157 ec30303_784_1_150

@[reducible] noncomputable def ec30303_784_1_196 :
    Nat :=
  ec30303_784_1_7 ec30303_784_1_194

@[reducible] noncomputable def ec30303_784_1_197 :
    Nat :=
  Nat.add ec30303_784_1_160 ec30303_784_1_165

@[reducible] noncomputable def ec30303_784_1_198 :
    Nat :=
  Nat.add ec30303_784_1_156 ec30303_784_1_177

@[reducible] noncomputable def ec30303_784_1_199 :
    Nat :=
  Nat.add ec30303_784_1_188 ec30303_784_1_135

@[reducible] noncomputable def ec30303_784_1_200 :
    Nat :=
  Nat.add ec30303_784_1_178 ec30303_784_1_154

@[reducible] noncomputable def ec30303_784_1_201 :
    Nat :=
  ec30303_784_1_7 ec30303_784_1_200

@[reducible] noncomputable def ec30303_784_1_202 :
    Nat :=
  Nat.add ec30303_784_1_180 ec30303_784_1_168

@[reducible] noncomputable def ec30303_784_1_203 :
    Nat :=
  Nat.add ec30303_784_1_175 ec30303_784_1_186

@[reducible] noncomputable def ec30303_784_1_204 :
    Nat :=
  Nat.add ec30303_784_1_171 ec30303_784_1_196

@[reducible] noncomputable def ec30303_784_1_205 :
    Nat :=
  Nat.add ec30303_784_1_191 ec30303_784_1_185

@[reducible] noncomputable def ec30303_784_1_206 :
    Nat :=
  Nat.add ec30303_784_1_174 ec30303_784_1_203

theorem ec30303_784_1_207 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec30303_784_1_15 ec30303_784_1_173 ec30303_784_1_5 ec30303_784_1_63 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 40000000004) ec30303_784_1_15 ec30303_784_1_173 ec30303_784_1_5 ec30303_784_1_153 ec30303_784_1_63 ec30303_784_1_181

@[reducible] noncomputable def ec30303_784_1_208 :
    Nat :=
  Nat.add ec30303_784_1_201 ec30303_784_1_198

@[reducible] noncomputable def ec30303_784_1_209 :
    Nat :=
  Nat.add ec30303_784_1_197 ec30303_784_1_202

@[reducible] noncomputable def ec30303_784_1_210 :
    Nat :=
  Nat.add ec30303_784_1_190 ec30303_784_1_208

@[reducible] noncomputable def ec30303_784_1_211 :
    Nat :=
  Nat.add ec30303_784_1_199 ec30303_784_1_206

@[reducible] noncomputable def ec30303_784_1_212 :
    Nat :=
  Nat.add ec30303_784_1_205 ec30303_784_1_209

@[reducible] noncomputable def ec30303_784_1_213 :
    Nat :=
  Nat.add ec30303_784_1_204 ec30303_784_1_210

@[reducible] noncomputable def ec30303_784_1_214 :
    Nat :=
  Nat.add ec30303_784_1_211 ec30303_784_1_213

theorem ec30303_784_1_215 :
    @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec30303_784_1_153 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 40000000004) ec30303_784_1_15 ec30303_784_1_173 (Nat.add ec30303_784_1_70 ec30303_784_1_103) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec30303_784_1_153 (nat_lit 0) (ec30303_784_1_28 ec30303_784_1_5) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec30303_784_1_183) (ec30303_784_1_182 ec30303_784_1_5 ec30303_784_1_153 ec30303_784_1_63 ec30303_784_1_181) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec30303_784_1_183 ec30303_784_1_70 ec30303_784_1_103 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec30303_784_1_183 ec30303_784_1_52 Bool.true (nat_lit 9999999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec30303_784_1_183 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec30303_784_1_27 (nat_lit 0) ec30303_784_1_31 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec30303_784_1_183) (ec30303_784_1_184 (nat_lit 1) ec30303_784_1_27 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec30303_784_1_207) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec30303_784_1_183 ec30303_784_1_47 ec30303_784_1_153 ec30303_784_1_54 ec30303_784_1_53 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec30303_784_1_183 ec30303_784_1_27 ec30303_784_1_32 (nat_lit 10000000000) (ec30303_784_1_182 (nat_lit 1) ec30303_784_1_27 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec30303_784_1_207)) (ec30303_784_1_184 ec30303_784_1_5 ec30303_784_1_153 ec30303_784_1_63 ec30303_784_1_181) ec30303_784_1_195))

@[reducible] noncomputable def ec30303_784_1_216 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2621440001572872) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2621440001572872) ec30303_784_1_20) :=
  fun (A : Real) ↦ ec30303_784_1_35 A ec30303_784_1_163

@[reducible] noncomputable def ec30303_784_1_225 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2621440001572872) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2621440001572872) ec30303_784_1_39) :=
  fun (A c : Real) ↦ ec30303_784_1_57 c (ec30303_784_1_216 A)

@[reducible] noncomputable def ec30303_784_1_234 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2621320001834996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2621320001834996) ec30303_784_1_23) :=
  fun (A c : Real) ↦ ec30303_784_1_33 (ec30303_784_1_222 A c) ec30303_784_1_176

@[reducible] noncomputable def ec30303_784_1_239 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2621440001572872) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2621440001572872) ec30303_784_1_51) :=
  fun (A c : Real) ↦ ec30303_784_1_60 (ec30303_784_1_221 A c) (ec30303_784_1_225 A c)

@[reducible] noncomputable def ec30303_784_1_242 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2621320001834996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2621320001834996) ec30303_784_1_34) :=
  fun (A c : Real) ↦ ec30303_784_1_56 (ec30303_784_1_237 A c) (ec30303_784_1_234 A c)

@[reducible] noncomputable def ec30303_784_1_243 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2621440001572872) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2621440001572872) ec30303_784_1_62) :=
  fun (A c : Real) ↦ ec30303_784_1_74 (ec30303_784_1_222 A c) (ec30303_784_1_239 A c)

@[reducible] noncomputable def ec30303_784_1_244 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2621440001572872) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2621440001572872) ec30303_784_1_73) :=
  fun (A c : Real) ↦ ec30303_784_1_81 (ec30303_784_1_233 A c) (ec30303_784_1_243 A c)

@[reducible] noncomputable def ec30303_784_1_245 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2621320001834996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2621320001834996) ec30303_784_1_55) :=
  fun (A c : Real) ↦ ec30303_784_1_67 (ec30303_784_1_238 A c) (ec30303_784_1_242 A c)

@[reducible] noncomputable def ec30303_784_1_246 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2621440001572872) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2621440001572872) ec30303_784_1_83) :=
  fun (A c : Real) ↦ ec30303_784_1_97 (ec30303_784_1_236 A c) (ec30303_784_1_244 A c)

@[reducible] noncomputable def ec30303_784_1_247 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2621320001834996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2621320001834996) ec30303_784_1_61) :=
  fun (A c : Real) ↦ ec30303_784_1_71 (ec30303_784_1_231 A c) (ec30303_784_1_245 A c)

@[reducible] noncomputable def ec30303_784_1_248 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (A c : Real) ↦ ec30303_784_1_88 (ec30303_784_1_247 A c)

theorem ec30303_784_1_249 :
    ∀ (A c : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2621320001834996) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2621320001834996) ec30303_784_1_72 (ec30303_784_1_247 A c) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2621320001834996) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2621320001834996) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2621320001834996) ec30303_784_1_72 (ec30303_784_1_247 A c)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec30303_784_1_72 d) :=
  fun (A c : Real) ↦ ec30303_784_1_82 (ec30303_784_1_247 A c)

theorem ec30303_784_1_250 :
    ∀ (A c : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2621320001834996) ec30303_784_1_72 (ec30303_784_1_247 A c) ec30303_784_1_72 (ec30303_784_1_247 A c) :=
  fun (A c : Real) ↦ ec30303_784_1_79 (ec30303_784_1_247 A c)

theorem ec30303_784_1_251 :
    ∀ (A c : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2621320001834996) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2621320001834996) ec30303_784_1_72 (ec30303_784_1_247 A c) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2621320001834996) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2621320001834996) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2621320001834996) ec30303_784_1_72 (ec30303_784_1_247 A c) d t :=
  fun (A c : Real) ↦ ec30303_784_1_87 (ec30303_784_1_247 A c)

theorem ec30303_784_1_252 :
    ∀ (A c : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2621320001834996) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2621320001834996) ec30303_784_1_72 (ec30303_784_1_247 A c) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2621320001834996) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2621320001834996) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2621320001834996) ec30303_784_1_72 (ec30303_784_1_247 A c)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec30303_784_1_72 d) :=
  fun (A c : Real) ↦ ec30303_784_1_86 (ec30303_784_1_247 A c)

theorem ec30303_784_1_253 :
    ∀ (A c x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec30303_784_1_248 A c) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec30303_784_1_248 A c) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (A c : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec30303_784_1_248 A c)

theorem ec30303_784_1_254 :
    ∀ (A c x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec30303_784_1_248 A c) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec30303_784_1_248 A c) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec30303_784_1_248 A c) (Nat.add k l) Bool.true :=
  fun (A c : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec30303_784_1_248 A c)

theorem ec30303_784_1_255 :
    ∀ (A c x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec30303_784_1_248 A c) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec30303_784_1_248 A c) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (A c : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec30303_784_1_248 A c)

theorem ec30303_784_1_256 :
    ∀ (A c : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec30303_784_1_248 A c) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec30303_784_1_248 A c) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec30303_784_1_248 A c) (Nat.add k l) (Bool.or s t) :=
  fun (A c : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec30303_784_1_248 A c)

theorem ec30303_784_1_257 :
    ∀ (A c : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec30303_784_1_248 A c) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec30303_784_1_248 A c) (Nat.mul (Nat.succ n) k) s :=
  fun (A c : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec30303_784_1_248 A c)

theorem ec30303_784_1_258 :
    ∀ (A c x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec30303_784_1_248 A c) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec30303_784_1_248 A c) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec30303_784_1_248 A c) (Nat.add k l) Bool.false :=
  fun (A c : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec30303_784_1_248 A c)

@[reducible] noncomputable def ec30303_784_1_259 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2621440001572872) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2621440001572872) ec30303_784_1_94) :=
  fun (A c : Real) ↦ ec30303_784_1_104 (ec30303_784_1_217 A c) (ec30303_784_1_246 A c)

theorem ec30303_784_1_260 :
    ∀ (A c : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2621440001572872) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2621440001572872) ec30303_784_1_101 (ec30303_784_1_259 A c) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2621440001572872) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2621440001572872) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2621440001572872) ec30303_784_1_101 (ec30303_784_1_259 A c) d t :=
  fun (A c : Real) ↦ ec30303_784_1_116 (ec30303_784_1_259 A c)

theorem ec30303_784_1_261 :
    ∀ (A c : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2621440001572872) ec30303_784_1_101 (ec30303_784_1_259 A c) ec30303_784_1_101 (ec30303_784_1_259 A c) :=
  fun (A c : Real) ↦ ec30303_784_1_115 (ec30303_784_1_259 A c)

theorem ec30303_784_1_262 :
    ∀ (A c : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2621440001572872) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2621440001572872) ec30303_784_1_101 (ec30303_784_1_259 A c) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2621440001572872) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2621440001572872) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2621440001572872) ec30303_784_1_101 (ec30303_784_1_259 A c)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec30303_784_1_101 d) :=
  fun (A c : Real) ↦ ec30303_784_1_114 (ec30303_784_1_259 A c)

theorem ec30303_784_1_263 :
    ∀ (A c : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2621440001572872) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2621440001572872) ec30303_784_1_101 (ec30303_784_1_259 A c) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2621440001572872) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2621440001572872) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2621440001572872) ec30303_784_1_101 (ec30303_784_1_259 A c)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec30303_784_1_101 d) :=
  fun (A c : Real) ↦ ec30303_784_1_112 (ec30303_784_1_259 A c)

@[reducible] noncomputable def ec30303_784_1_264 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (A c : Real) ↦ ec30303_784_1_113 (ec30303_784_1_259 A c)

theorem ec30303_784_1_265 :
    ∀ (A c x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec30303_784_1_264 A c) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec30303_784_1_264 A c) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec30303_784_1_264 A c) (Nat.add k l) Bool.false :=
  fun (A c : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec30303_784_1_264 A c)

theorem ec30303_784_1_266 :
    ∀ (A c : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec30303_784_1_264 A c) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec30303_784_1_264 A c) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec30303_784_1_264 A c) (Nat.add k l) (Bool.or s t) :=
  fun (A c : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec30303_784_1_264 A c)

theorem ec30303_784_1_267 :
    ∀ (A c x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec30303_784_1_264 A c) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec30303_784_1_264 A c) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (A c : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec30303_784_1_264 A c)

theorem ec30303_784_1_268 :
    ∀ (A c x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec30303_784_1_264 A c) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec30303_784_1_264 A c) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec30303_784_1_264 A c) (Nat.add k l) Bool.false :=
  fun (A c : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec30303_784_1_264 A c)

theorem ec30303_784_1_269 :
    ∀ (A c x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec30303_784_1_264 A c) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec30303_784_1_264 A c) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (A c : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec30303_784_1_264 A c)

theorem ec30303_784_1_270 :
    ∀ (A c : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec30303_784_1_264 A c) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec30303_784_1_264 A c) (Nat.mul (Nat.succ n) k) s :=
  fun (A c : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec30303_784_1_264 A c)

theorem ec30303_784_1_271 :
    ∀ (A c x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec30303_784_1_264 A c) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec30303_784_1_264 A c) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec30303_784_1_264 A c) (Nat.add k l) Bool.true :=
  fun (A c : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec30303_784_1_264 A c)

theorem ec30303_784_1_273 :
    ∀ (A c : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2621320001834996) ec30303_784_1_72 (ec30303_784_1_247 A c) ec30303_784_1_61 (ec30303_784_1_245 A c) :=
  fun (A c : Real) ↦ ec30303_784_1_251 A c ec30303_784_1_61 (ec30303_784_1_231 A c) (ec30303_784_1_245 A c) (ec30303_784_1_250 A c)

theorem ec30303_784_1_274 :
    ∀ (A c : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2621440001572872) ec30303_784_1_101 (ec30303_784_1_259 A c) ec30303_784_1_94 (ec30303_784_1_246 A c) :=
  fun (A c : Real) ↦ ec30303_784_1_260 A c ec30303_784_1_94 (ec30303_784_1_217 A c) (ec30303_784_1_246 A c) (ec30303_784_1_261 A c)

theorem ec30303_784_1_275 :
    ∀ (A c : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2621320001834996) ec30303_784_1_72 (ec30303_784_1_247 A c) ec30303_784_1_55 (ec30303_784_1_242 A c) :=
  fun (A c : Real) ↦ ec30303_784_1_251 A c ec30303_784_1_55 (ec30303_784_1_238 A c) (ec30303_784_1_242 A c) (ec30303_784_1_273 A c)

theorem ec30303_784_1_276 :
    ∀ (A c : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2621440001572872) ec30303_784_1_101 (ec30303_784_1_259 A c) ec30303_784_1_83 (ec30303_784_1_244 A c) :=
  fun (A c : Real) ↦ ec30303_784_1_260 A c ec30303_784_1_83 (ec30303_784_1_236 A c) (ec30303_784_1_244 A c) (ec30303_784_1_274 A c)

theorem ec30303_784_1_277 :
    ∀ (A c : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2621320001834996) ec30303_784_1_72 (ec30303_784_1_247 A c) ec30303_784_1_34 (ec30303_784_1_234 A c) :=
  fun (A c : Real) ↦ ec30303_784_1_251 A c ec30303_784_1_34 (ec30303_784_1_237 A c) (ec30303_784_1_234 A c) (ec30303_784_1_275 A c)

theorem ec30303_784_1_278 :
    ∀ (A c : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2621440001572872) ec30303_784_1_101 (ec30303_784_1_259 A c) ec30303_784_1_73 (ec30303_784_1_243 A c) :=
  fun (A c : Real) ↦ ec30303_784_1_260 A c ec30303_784_1_73 (ec30303_784_1_233 A c) (ec30303_784_1_243 A c) (ec30303_784_1_276 A c)

theorem ec30303_784_1_279 :
    ∀ (A c : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2621320001834996) ec30303_784_1_72 (ec30303_784_1_247 A c)) (ec30303_784_1_222 A c) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec30303_784_1_72 ec30303_784_1_23) :=
  fun (A c : Real) ↦ ec30303_784_1_252 A c ec30303_784_1_23 (ec30303_784_1_222 A c) ec30303_784_1_176 (ec30303_784_1_277 A c)

theorem ec30303_784_1_280 :
    ∀ (A c : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2621320001834996) ec30303_784_1_72 (ec30303_784_1_247 A c) ec30303_784_1_23 ec30303_784_1_176 :=
  fun (A c : Real) ↦ ec30303_784_1_251 A c ec30303_784_1_23 (ec30303_784_1_222 A c) ec30303_784_1_176 (ec30303_784_1_277 A c)

theorem ec30303_784_1_282 :
    ∀ (A c : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2621320001834996) ec30303_784_1_72 (ec30303_784_1_247 A c) ec30303_784_1_3 ec30303_784_1_66 :=
  fun (A c : Real) ↦ ec30303_784_1_251 A c ec30303_784_1_3 ec30303_784_1_153 ec30303_784_1_66 (ec30303_784_1_280 A c)

theorem ec30303_784_1_283 :
    ∀ (A c : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2621440001572872) ec30303_784_1_101 (ec30303_784_1_259 A c) ec30303_784_1_62 (ec30303_784_1_239 A c) :=
  fun (A c : Real) ↦ ec30303_784_1_260 A c ec30303_784_1_62 (ec30303_784_1_222 A c) (ec30303_784_1_239 A c) (ec30303_784_1_278 A c)

theorem ec30303_784_1_284 :
    ∀ (A c : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2621320001834996) ec30303_784_1_72 (ec30303_784_1_247 A c)) ec30303_784_1_27 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec30303_784_1_72 (nat_lit 1)) :=
  fun (A c : Real) ↦ ec30303_784_1_252 A c (nat_lit 1) ec30303_784_1_27 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2621320001834996)) (ec30303_784_1_282 A c)

theorem ec30303_784_1_285 :
    ∀ (A c : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2621440001572872) ec30303_784_1_101 (ec30303_784_1_259 A c) ec30303_784_1_51 (ec30303_784_1_225 A c) :=
  fun (A c : Real) ↦ ec30303_784_1_260 A c ec30303_784_1_51 (ec30303_784_1_221 A c) (ec30303_784_1_225 A c) (ec30303_784_1_283 A c)

theorem ec30303_784_1_286 :
    ∀ (A c : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2621440001572872) ec30303_784_1_101 (ec30303_784_1_259 A c) ec30303_784_1_39 (ec30303_784_1_216 A) :=
  fun (A c : Real) ↦ ec30303_784_1_260 A c ec30303_784_1_39 c (ec30303_784_1_216 A) (ec30303_784_1_285 A c)

theorem ec30303_784_1_287 :
    ∀ (A c : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2621440001572872) ec30303_784_1_101 (ec30303_784_1_259 A c)) c (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec30303_784_1_101 ec30303_784_1_39) :=
  fun (A c : Real) ↦ ec30303_784_1_263 A c ec30303_784_1_39 c (ec30303_784_1_216 A) (ec30303_784_1_285 A c)

theorem ec30303_784_1_288 :
    ∀ (A c : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2621440001572872) ec30303_784_1_101 (ec30303_784_1_259 A c) ec30303_784_1_20 ec30303_784_1_163 :=
  fun (A c : Real) ↦ ec30303_784_1_260 A c ec30303_784_1_20 A ec30303_784_1_163 (ec30303_784_1_286 A c)

theorem ec30303_784_1_289 :
    ∀ (A c : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2621440001572872) ec30303_784_1_101 (ec30303_784_1_259 A c) ec30303_784_1_9 ec30303_784_1_68 :=
  fun (A c : Real) ↦ ec30303_784_1_260 A c ec30303_784_1_9 ec30303_784_1_134 ec30303_784_1_68 (ec30303_784_1_288 A c)

theorem ec30303_784_1_290 :
    ∀ (A c : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2621440001572872) ec30303_784_1_101 (ec30303_784_1_259 A c)) ec30303_784_1_27 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec30303_784_1_101 (nat_lit 1)) :=
  fun (A c : Real) ↦ ec30303_784_1_263 A c (nat_lit 1) ec30303_784_1_27 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2621440001572872)) (ec30303_784_1_289 A c)

theorem ec30303_784_1_291 :
    ∀ (A c : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2621440001572872) ec30303_784_1_101 (ec30303_784_1_259 A c)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec30303_784_1_27) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec30303_784_1_101 (nat_lit 1)) :=
  fun (A c : Real) ↦ ec30303_784_1_262 A c (nat_lit 1) ec30303_784_1_27 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2621440001572872)) (ec30303_784_1_289 A c)

theorem ec30303_784_1_292 :
    ∀ (A c : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2621320001834996) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2621320001834996) ec30303_784_1_72 (ec30303_784_1_247 A c) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2621320001834996) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2621320001834996) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2621320001834996) ec30303_784_1_72 (ec30303_784_1_247 A c)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec30303_784_1_72 d) :=
  fun (A c : Real) ↦ ec30303_784_1_252 A c

theorem ec30303_784_1_294 :
    ∀ (A c : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2621320001834996) ec30303_784_1_72 (ec30303_784_1_247 A c) ec30303_784_1_61 (ec30303_784_1_245 A c) :=
  fun (A c : Real) ↦ ec30303_784_1_273 A c

@[reducible] noncomputable def ec30303_784_1_296 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (A c : Real) ↦ ec30303_784_1_248 A c

theorem ec30303_784_1_297 :
    ∀ (A c : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec30303_784_1_248 A c) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec30303_784_1_248 A c) (Nat.mul (Nat.succ n) k) s :=
  fun (A c : Real) ↦ ec30303_784_1_257 A c

theorem ec30303_784_1_298 :
    ∀ (A c : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2621320001834996) ec30303_784_1_72 (ec30303_784_1_247 A c)) ec30303_784_1_27 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec30303_784_1_72 (nat_lit 1)) :=
  fun (A c : Real) ↦ ec30303_784_1_284 A c

@[reducible] noncomputable def ec30303_784_1_299 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2621320001834996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2621320001834996) ec30303_784_1_23) :=
  fun (A c : Real) ↦ ec30303_784_1_234 A c

theorem ec30303_784_1_300 :
    ∀ (A c : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2621320001834996) ec30303_784_1_72 (ec30303_784_1_247 A c) ec30303_784_1_55 (ec30303_784_1_242 A c) :=
  fun (A c : Real) ↦ ec30303_784_1_275 A c

theorem ec30303_784_1_302 :
    ∀ (A c : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2621320001834996) ec30303_784_1_72 (ec30303_784_1_247 A c) ec30303_784_1_72 (ec30303_784_1_247 A c) :=
  fun (A c : Real) ↦ ec30303_784_1_250 A c

theorem ec30303_784_1_304 :
    ∀ (A c x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec30303_784_1_248 A c) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec30303_784_1_248 A c) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (A c : Real) ↦ ec30303_784_1_253 A c

theorem ec30303_784_1_305 :
    ∀ (A c x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec30303_784_1_248 A c) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec30303_784_1_248 A c) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec30303_784_1_248 A c) (Nat.add k l) Bool.false :=
  fun (A c : Real) ↦ ec30303_784_1_258 A c

theorem ec30303_784_1_306 :
    ∀ (A c : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2621320001834996) ec30303_784_1_72 (ec30303_784_1_247 A c)) (ec30303_784_1_222 A c) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec30303_784_1_72 ec30303_784_1_23) :=
  fun (A c : Real) ↦ ec30303_784_1_279 A c

@[reducible] noncomputable def ec30303_784_1_308 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2621320001834996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2621320001834996) ec30303_784_1_55) :=
  fun (A c : Real) ↦ ec30303_784_1_245 A c

@[reducible] noncomputable def ec30303_784_1_309 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2621320001834996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2621320001834996) ec30303_784_1_34) :=
  fun (A c : Real) ↦ ec30303_784_1_242 A c

theorem ec30303_784_1_310 :
    ∀ (A c : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec30303_784_1_248 A c) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec30303_784_1_248 A c) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec30303_784_1_248 A c) (Nat.add k l) (Bool.or s t) :=
  fun (A c : Real) ↦ ec30303_784_1_256 A c

theorem ec30303_784_1_311 :
    ∀ (A c x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec30303_784_1_248 A c) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec30303_784_1_248 A c) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec30303_784_1_248 A c) (Nat.add k l) Bool.true :=
  fun (A c : Real) ↦ ec30303_784_1_254 A c

theorem ec30303_784_1_312 :
    ∀ (A c : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2621320001834996) ec30303_784_1_72 (ec30303_784_1_247 A c) ec30303_784_1_23 ec30303_784_1_176 :=
  fun (A c : Real) ↦ ec30303_784_1_280 A c

theorem ec30303_784_1_313 :
    ∀ (A c : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2621320001834996) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2621320001834996) ec30303_784_1_72 (ec30303_784_1_247 A c) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2621320001834996) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2621320001834996) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2621320001834996) ec30303_784_1_72 (ec30303_784_1_247 A c)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec30303_784_1_72 d) :=
  fun (A c : Real) ↦ ec30303_784_1_249 A c

theorem ec30303_784_1_314 :
    ∀ (A c x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec30303_784_1_248 A c) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec30303_784_1_248 A c) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (A c : Real) ↦ ec30303_784_1_255 A c

theorem ec30303_784_1_318 :
    ∀ (A c : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2621440001572872) ec30303_784_1_101 (ec30303_784_1_259 A c) ec30303_784_1_83 (ec30303_784_1_244 A c) :=
  fun (A c : Real) ↦ ec30303_784_1_276 A c

theorem ec30303_784_1_319 :
    ∀ (A c : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2621440001572872) ec30303_784_1_101 (ec30303_784_1_259 A c) ec30303_784_1_73 (ec30303_784_1_243 A c) :=
  fun (A c : Real) ↦ ec30303_784_1_278 A c

theorem ec30303_784_1_320 :
    ∀ (A c x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec30303_784_1_264 A c) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec30303_784_1_264 A c) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec30303_784_1_264 A c) (Nat.add k l) Bool.true :=
  fun (A c : Real) ↦ ec30303_784_1_271 A c

theorem ec30303_784_1_321 :
    ∀ (A c : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2621440001572872) ec30303_784_1_101 (ec30303_784_1_259 A c) ec30303_784_1_62 (ec30303_784_1_239 A c) :=
  fun (A c : Real) ↦ ec30303_784_1_283 A c

@[reducible] noncomputable def ec30303_784_1_322 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2621440001572872) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2621440001572872) ec30303_784_1_62) :=
  fun (A c : Real) ↦ ec30303_784_1_243 A c

theorem ec30303_784_1_323 :
    ∀ (A c : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2621440001572872) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2621440001572872) ec30303_784_1_101 (ec30303_784_1_259 A c) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2621440001572872) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2621440001572872) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2621440001572872) ec30303_784_1_101 (ec30303_784_1_259 A c)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec30303_784_1_101 d) :=
  fun (A c : Real) ↦ ec30303_784_1_263 A c

theorem ec30303_784_1_324 :
    ∀ (A c : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2621440001572872) ec30303_784_1_101 (ec30303_784_1_259 A c)) ec30303_784_1_27 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec30303_784_1_101 (nat_lit 1)) :=
  fun (A c : Real) ↦ ec30303_784_1_290 A c

theorem ec30303_784_1_325 :
    ∀ (A c : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2621440001572872) ec30303_784_1_101 (ec30303_784_1_259 A c) ec30303_784_1_94 (ec30303_784_1_246 A c) :=
  fun (A c : Real) ↦ ec30303_784_1_274 A c

theorem ec30303_784_1_326 :
    ∀ (A c : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2621440001572872) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2621440001572872) ec30303_784_1_101 (ec30303_784_1_259 A c) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2621440001572872) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2621440001572872) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2621440001572872) ec30303_784_1_101 (ec30303_784_1_259 A c)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec30303_784_1_101 d) :=
  fun (A c : Real) ↦ ec30303_784_1_262 A c

@[reducible] noncomputable def ec30303_784_1_327 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (A c : Real) ↦ ec30303_784_1_264 A c

theorem ec30303_784_1_330 :
    ∀ (A c : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2621440001572872) ec30303_784_1_101 (ec30303_784_1_259 A c)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec30303_784_1_27) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec30303_784_1_101 (nat_lit 1)) :=
  fun (A c : Real) ↦ ec30303_784_1_291 A c

theorem ec30303_784_1_332 :
    ∀ (A c : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2621440001572872) ec30303_784_1_101 (ec30303_784_1_259 A c) ec30303_784_1_39 (ec30303_784_1_216 A) :=
  fun (A c : Real) ↦ ec30303_784_1_286 A c

theorem ec30303_784_1_333 :
    ∀ (A c x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec30303_784_1_264 A c) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec30303_784_1_264 A c) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec30303_784_1_264 A c) (Nat.add k l) Bool.false :=
  fun (A c : Real) ↦ ec30303_784_1_268 A c

@[reducible] noncomputable def ec30303_784_1_335 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2621440001572872) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2621440001572872) ec30303_784_1_51) :=
  fun (A c : Real) ↦ ec30303_784_1_239 A c

theorem ec30303_784_1_337 :
    ∀ (A c x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec30303_784_1_264 A c) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec30303_784_1_264 A c) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (A c : Real) ↦ ec30303_784_1_269 A c

theorem ec30303_784_1_338 :
    ∀ (A c x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec30303_784_1_264 A c) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec30303_784_1_264 A c) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec30303_784_1_264 A c) (Nat.add k l) Bool.false :=
  fun (A c : Real) ↦ ec30303_784_1_265 A c

theorem ec30303_784_1_339 :
    ∀ (A c : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2621440001572872) ec30303_784_1_101 (ec30303_784_1_259 A c) ec30303_784_1_20 ec30303_784_1_163 :=
  fun (A c : Real) ↦ ec30303_784_1_288 A c

theorem ec30303_784_1_340 :
    ∀ (A c : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2621440001572872) ec30303_784_1_101 (ec30303_784_1_259 A c)) c (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec30303_784_1_101 ec30303_784_1_39) :=
  fun (A c : Real) ↦ ec30303_784_1_287 A c

theorem ec30303_784_1_341 :
    ∀ (A c x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec30303_784_1_264 A c) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec30303_784_1_264 A c) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (A c : Real) ↦ ec30303_784_1_267 A c

@[reducible] noncomputable def ec30303_784_1_342 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2621440001572872) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2621440001572872) ec30303_784_1_39) :=
  fun (A c : Real) ↦ ec30303_784_1_225 A c

theorem ec30303_784_1_343 :
    ∀ (A c : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec30303_784_1_264 A c) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec30303_784_1_264 A c) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec30303_784_1_264 A c) (Nat.add k l) (Bool.or s t) :=
  fun (A c : Real) ↦ ec30303_784_1_266 A c

theorem ec30303_784_1_344 :
    ∀ (A c : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2621440001572872) ec30303_784_1_101 (ec30303_784_1_259 A c) ec30303_784_1_101 (ec30303_784_1_259 A c) :=
  fun (A c : Real) ↦ ec30303_784_1_261 A c

@[reducible] noncomputable def ec30303_784_1_345 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2621440001572872) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2621440001572872) ec30303_784_1_83) :=
  fun (A c : Real) ↦ ec30303_784_1_246 A c

@[reducible] noncomputable def ec30303_784_1_347 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2621440001572872) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2621440001572872) ec30303_784_1_73) :=
  fun (A c : Real) ↦ ec30303_784_1_244 A c

theorem ec30303_784_1_348 :
    ∀ (A c : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec30303_784_1_264 A c) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec30303_784_1_264 A c) (Nat.mul (Nat.succ n) k) s :=
  fun (A c : Real) ↦ ec30303_784_1_270 A c

theorem ec30303_784_1_349 :
    ∀ (A c κ H : Real), @LE.le.{0} Real Real.instLE ec30303_784_1_134 A → @LE.le.{0} Real Real.instLE ec30303_784_1_27 c → @LE.le.{0} Real Real.instLE κ (ec30303_784_1_84 (ec30303_784_1_45 (ec30303_784_1_30 A c))) → @LE.le.{0} Real Real.instLE (ec30303_784_1_45 (ec30303_784_1_30 A c)) H → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A (ec30303_784_1_49 A) κ H c (ec30303_784_1_222 A c) (ec30303_784_1_228 A c) :=
  fun (A c κ H : Real) (hA : @LE.le.{0} Real Real.instLE ec30303_784_1_134 A) (hc : @LE.le.{0} Real Real.instLE ec30303_784_1_27 c) (hκ : @LE.le.{0} Real Real.instLE κ (ec30303_784_1_84 (ec30303_784_1_45 (ec30303_784_1_30 A c)))) (hH : @LE.le.{0} Real Real.instLE (ec30303_784_1_45 (ec30303_784_1_30 A c)) H) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.mk A (ec30303_784_1_49 A) κ H c (ec30303_784_1_222 A c) (ec30303_784_1_228 A c) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale.mk (ec30303_784_1_222 A c) (ec30303_784_1_228 A c) H (ec30303_784_1_272 A c hA hc) (@ec30303_784_1_59 (ec30303_784_1_232 A c) (ec30303_784_1_229 A c) (@Classical.byContradiction (@LE.le.{0} Real Real.instLE (ec30303_784_1_232 A c) (ec30303_784_1_229 A c)) fun (h : Not (@LE.le.{0} Real Real.instLE (ec30303_784_1_232 A c) (ec30303_784_1_229 A c))) ↦ ec30303_784_1_85 (ec30303_784_1_247 A c) ec30303_784_1_212 (ec30303_784_1_310 A c ec30303_784_1_205 ec30303_784_1_209 Bool.true Bool.true (ec30303_784_1_310 A c ec30303_784_1_191 ec30303_784_1_185 Bool.true Bool.true (ec30303_784_1_297 A c ec30303_784_1_189 Bool.true (nat_lit 2) (ec30303_784_1_311 A c (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec30303_784_1_316 A c)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec30303_784_1_315 A c) ec30303_784_1_44) ec30303_784_1_136 ec30303_784_1_155 (ec30303_784_1_314 A c (ec30303_784_1_316 A c) ec30303_784_1_133 (nat_lit 65536) (ec30303_784_1_313 A c ec30303_784_1_61 (ec30303_784_1_316 A c) (ec30303_784_1_308 A c) (ec30303_784_1_302 A c))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec30303_784_1_296 A c) (ec30303_784_1_315 A c) ec30303_784_1_44 ec30303_784_1_100 ec30303_784_1_91 (ec30303_784_1_306 A c) (ec30303_784_1_304 A c ec30303_784_1_27 ec30303_784_1_89 (nat_lit 1048576) (ec30303_784_1_298 A c))) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec30303_784_1_315 A c)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec30303_784_1_315 A c) (ec30303_784_1_161 (ec30303_784_1_315 A c) ec30303_784_1_215 (ec30303_784_1_317 A c hA hc)))))) (ec30303_784_1_310 A c ec30303_784_1_107 ec30303_784_1_162 Bool.true Bool.false (ec30303_784_1_297 A c ec30303_784_1_95 Bool.true (nat_lit 655329996854271) (ec30303_784_1_311 A c OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec30303_784_1_27 (nat_lit 0) ec30303_784_1_89 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec30303_784_1_296 A c)) (ec30303_784_1_298 A c) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec30303_784_1_297 A c ec30303_784_1_159 Bool.false (nat_lit 65532) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec30303_784_1_296 A c) ec30303_784_1_153 (ec30303_784_1_315 A c) ec30303_784_1_90 ec30303_784_1_100 (ec30303_784_1_313 A c ec30303_784_1_3 ec30303_784_1_153 ec30303_784_1_66 (ec30303_784_1_312 A c)) (ec30303_784_1_306 A c) (ec30303_784_1_317 A c hA hc))))) (ec30303_784_1_310 A c ec30303_784_1_197 ec30303_784_1_202 Bool.false Bool.true (ec30303_784_1_310 A c ec30303_784_1_160 ec30303_784_1_165 Bool.false Bool.false (ec30303_784_1_297 A c ec30303_784_1_152 Bool.false (nat_lit 65532) (ec30303_784_1_305 A c ec30303_784_1_47 ec30303_784_1_153 ec30303_784_1_93 ec30303_784_1_92 (ec30303_784_1_314 A c ec30303_784_1_27 ec30303_784_1_80 (nat_lit 10000000000) (ec30303_784_1_313 A c (nat_lit 1) ec30303_784_1_27 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2621320001834996)) (ec30303_784_1_282 A c))) (ec30303_784_1_292 A c ec30303_784_1_3 ec30303_784_1_153 ec30303_784_1_66 (ec30303_784_1_312 A c)) ec30303_784_1_195)) (ec30303_784_1_297 A c ec30303_784_1_164 Bool.false (nat_lit 65535) (ec30303_784_1_305 A c (ec30303_784_1_315 A c) (ec30303_784_1_303 A c) ec30303_784_1_102 ec30303_784_1_111 (ec30303_784_1_313 A c ec30303_784_1_23 (ec30303_784_1_315 A c) ec30303_784_1_176 (ec30303_784_1_277 A c)) (ec30303_784_1_292 A c ec30303_784_1_34 (ec30303_784_1_303 A c) (ec30303_784_1_299 A c) (ec30303_784_1_300 A c)) (ec30303_784_1_307 A c).2))) (ec30303_784_1_310 A c ec30303_784_1_180 ec30303_784_1_168 Bool.false Bool.true (ec30303_784_1_297 A c ec30303_784_1_172 Bool.false (nat_lit 65535) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec30303_784_1_296 A c) (ec30303_784_1_301 A c) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec30303_784_1_316 A c)) ec30303_784_1_121 ec30303_784_1_139 (ec30303_784_1_313 A c ec30303_784_1_55 (ec30303_784_1_301 A c) (ec30303_784_1_309 A c) (ec30303_784_1_294 A c)) (ec30303_784_1_304 A c (ec30303_784_1_316 A c) ec30303_784_1_128 (nat_lit 3) (ec30303_784_1_292 A c ec30303_784_1_61 (ec30303_784_1_316 A c) (ec30303_784_1_308 A c) (ec30303_784_1_302 A c))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec30303_784_1_315 A c) ec30303_784_1_26 (@Eq.refl.{1} Bool Bool.true)).2.2.1)) (ec30303_784_1_297 A c ec30303_784_1_166 Bool.true (nat_lit 65535) (ec30303_784_1_311 A c (ec30303_784_1_303 A c) (ec30303_784_1_301 A c) ec30303_784_1_117 ec30303_784_1_123 (ec30303_784_1_313 A c ec30303_784_1_34 (ec30303_784_1_303 A c) (ec30303_784_1_299 A c) (ec30303_784_1_300 A c)) (ec30303_784_1_292 A c ec30303_784_1_55 (ec30303_784_1_301 A c) (ec30303_784_1_309 A c) (ec30303_784_1_294 A c)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.false (ec30303_784_1_295 A c) (ec30303_784_1_293 A c) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec30303_784_1_293 A c) (ec30303_784_1_295 A c) h) (ec30303_784_1_307 A c).1)))))) (@Eq.refl.{1} Bool Bool.true))) (@Eq.mp.{0} (@LE.le.{0} Real Real.instLE (ec30303_784_1_220 A c) H) (@LE.le.{0} Real Real.instLE (ec30303_784_1_230 A c) H) (ec30303_784_1_241 A c (fun (_a : Real) ↦ @LE.le.{0} Real Real.instLE _a H) (ec30303_784_1_281 A c)) hH)) hA (@ec30303_784_1_12 (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.cut A)) (@Eq.mp.{0} (@LE.le.{0} Real Real.instLE κ (ec30303_784_1_84 (ec30303_784_1_220 A c))) (@LE.le.{0} Real Real.instLE κ (ec30303_784_1_84 (ec30303_784_1_230 A c))) (ec30303_784_1_241 A c (fun (_a : Real) ↦ @LE.le.{0} Real Real.instLE κ (ec30303_784_1_84 _a)) (ec30303_784_1_281 A c)) hκ) (@ec30303_784_1_2 (ec30303_784_1_42 A) (ec30303_784_1_42 (ec30303_784_1_217 A c)) (ec30303_784_1_222 A c) (@ec30303_784_1_58 A (ec30303_784_1_217 A c) (ec30303_784_1_240 A c hc)) (ec30303_784_1_192 (ec30303_784_1_217 A c))) hc (@Classical.byContradiction (@LE.le.{0} Real Real.instLE c (ec30303_784_1_235 A c)) fun (h : Not (@LE.le.{0} Real Real.instLE c (ec30303_784_1_235 A c))) ↦ ec30303_784_1_109 (ec30303_784_1_259 A c) ec30303_784_1_214 (ec30303_784_1_343 A c ec30303_784_1_211 ec30303_784_1_213 Bool.true Bool.true (ec30303_784_1_343 A c ec30303_784_1_199 ec30303_784_1_206 Bool.true Bool.false (ec30303_784_1_343 A c ec30303_784_1_188 ec30303_784_1_135 Bool.true Bool.true (ec30303_784_1_348 A c ec30303_784_1_187 Bool.true (nat_lit 99) (ec30303_784_1_320 A c (ec30303_784_1_334 A c) c ec30303_784_1_147 ec30303_784_1_138 (ec30303_784_1_326 A c ec30303_784_1_73 (ec30303_784_1_334 A c) (ec30303_784_1_322 A c) (ec30303_784_1_318 A c)) (ec30303_784_1_340 A c) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe c (ec30303_784_1_235 A c) h))) (ec30303_784_1_348 A c ec30303_784_1_124 Bool.true (nat_lit 655359999016859) (ec30303_784_1_320 A c OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec30303_784_1_27 (nat_lit 0) ec30303_784_1_118 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec30303_784_1_327 A c)) (ec30303_784_1_324 A c) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))) (ec30303_784_1_343 A c ec30303_784_1_174 ec30303_784_1_203 Bool.false Bool.false (ec30303_784_1_348 A c ec30303_784_1_169 Bool.false (nat_lit 65535) (ec30303_784_1_333 A c ec30303_784_1_134 A ec30303_784_1_127 ec30303_784_1_130 (ec30303_784_1_326 A c ec30303_784_1_9 ec30303_784_1_134 ec30303_784_1_68 (ec30303_784_1_339 A c)) (ec30303_784_1_323 A c ec30303_784_1_20 A ec30303_784_1_163 (ec30303_784_1_332 A c)) hA)) (ec30303_784_1_343 A c ec30303_784_1_175 ec30303_784_1_186 Bool.false Bool.false (ec30303_784_1_348 A c ec30303_784_1_170 Bool.false (nat_lit 65435) (ec30303_784_1_333 A c ec30303_784_1_27 c ec30303_784_1_110 ec30303_784_1_138 (ec30303_784_1_330 A c) (ec30303_784_1_340 A c) hc)) (ec30303_784_1_333 A c (ec30303_784_1_331 A c) (ec30303_784_1_346 A c) ec30303_784_1_143 ec30303_784_1_144 (ec30303_784_1_326 A c ec30303_784_1_51 (ec30303_784_1_331 A c) (ec30303_784_1_342 A c) (ec30303_784_1_321 A c)) (ec30303_784_1_323 A c ec30303_784_1_62 (ec30303_784_1_346 A c) (ec30303_784_1_335 A c) (ec30303_784_1_319 A c)) (ec30303_784_1_219 A c))))) (ec30303_784_1_343 A c ec30303_784_1_204 ec30303_784_1_210 Bool.false Bool.true (ec30303_784_1_343 A c ec30303_784_1_171 ec30303_784_1_196 Bool.false Bool.false (ec30303_784_1_348 A c ec30303_784_1_167 Bool.false (nat_lit 65535) (ec30303_784_1_338 A c ec30303_784_1_47 ec30303_784_1_134 ec30303_784_1_125 ec30303_784_1_122 (ec30303_784_1_337 A c ec30303_784_1_27 ec30303_784_1_110 (nat_lit 10000000000) (ec30303_784_1_330 A c)) (ec30303_784_1_323 A c ec30303_784_1_9 ec30303_784_1_134 ec30303_784_1_68 (ec30303_784_1_339 A c)) ec30303_784_1_179)) (ec30303_784_1_348 A c ec30303_784_1_194 Bool.false (nat_lit 65535) (ec30303_784_1_338 A c (ec30303_784_1_328 A c) (ec30303_784_1_336 A c) ec30303_784_1_157 ec30303_784_1_150 (ec30303_784_1_326 A c ec30303_784_1_94 (ec30303_784_1_328 A c) (ec30303_784_1_345 A c) (ec30303_784_1_344 A c)) (ec30303_784_1_323 A c ec30303_784_1_83 (ec30303_784_1_336 A c) (ec30303_784_1_347 A c) (ec30303_784_1_325 A c)) (ec30303_784_1_329 A c).2))) (ec30303_784_1_343 A c ec30303_784_1_190 ec30303_784_1_208 Bool.false Bool.true (ec30303_784_1_338 A c (ec30303_784_1_346 A c) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) (ec30303_784_1_334 A c)) ec30303_784_1_145 ec30303_784_1_151 (ec30303_784_1_326 A c ec30303_784_1_62 (ec30303_784_1_346 A c) (ec30303_784_1_335 A c) (ec30303_784_1_319 A c)) (ec30303_784_1_341 A c (ec30303_784_1_334 A c) ec30303_784_1_148 (nat_lit 100) (ec30303_784_1_323 A c ec30303_784_1_73 (ec30303_784_1_334 A c) (ec30303_784_1_322 A c) (ec30303_784_1_318 A c))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec30303_784_1_334 A c) (ec30303_784_1_346 A c) Bool.false (nat_lit 1) (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.right (ec30303_784_1_346 A c) ec30303_784_1_120 Bool.false (nat_lit 1) (nat_lit 100) ec30303_784_1_132))) (ec30303_784_1_343 A c ec30303_784_1_201 ec30303_784_1_198 Bool.false Bool.true (ec30303_784_1_348 A c ec30303_784_1_200 Bool.false (nat_lit 65535) (ec30303_784_1_338 A c (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add A c) (ec30303_784_1_328 A c) ec30303_784_1_178 ec30303_784_1_154 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec30303_784_1_327 A c) A c ec30303_784_1_131 ec30303_784_1_137 (ec30303_784_1_326 A c ec30303_784_1_20 A ec30303_784_1_163 (ec30303_784_1_332 A c)) (ec30303_784_1_326 A c ec30303_784_1_39 c (ec30303_784_1_216 A) (ec30303_784_1_285 A c))) (ec30303_784_1_323 A c ec30303_784_1_94 (ec30303_784_1_328 A c) (ec30303_784_1_345 A c) (ec30303_784_1_344 A c)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule A c))) (ec30303_784_1_320 A c (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec30303_784_1_336 A c)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec30303_784_1_331 A c) ec30303_784_1_44) ec30303_784_1_156 ec30303_784_1_177 (ec30303_784_1_337 A c (ec30303_784_1_336 A c) ec30303_784_1_149 (nat_lit 65536) (ec30303_784_1_326 A c ec30303_784_1_83 (ec30303_784_1_336 A c) (ec30303_784_1_347 A c) (ec30303_784_1_325 A c))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec30303_784_1_327 A c) (ec30303_784_1_331 A c) ec30303_784_1_44 ec30303_784_1_141 ec30303_784_1_126 (ec30303_784_1_323 A c ec30303_784_1_51 (ec30303_784_1_331 A c) (ec30303_784_1_342 A c) (ec30303_784_1_321 A c)) (ec30303_784_1_341 A c ec30303_784_1_27 ec30303_784_1_118 (nat_lit 1048576) (ec30303_784_1_324 A c))) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec30303_784_1_331 A c)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec30303_784_1_331 A c) (ec30303_784_1_329 A c).1))))))) (@Eq.refl.{1} Bool Bool.true))

theorem ec30303_784_1_350 :
    ∀ (A c κ H : Real), @LE.le.{0} Real Real.instLE ec30303_784_1_134 A → @LE.le.{0} Real Real.instLE ec30303_784_1_27 c → @LE.le.{0} Real Real.instLE κ (ec30303_784_1_84 (ec30303_784_1_45 (ec30303_784_1_30 A c))) → @LE.le.{0} Real Real.instLE (ec30303_784_1_45 (ec30303_784_1_30 A c)) H → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale (ec30303_784_1_222 A c) (ec30303_784_1_228 A c) H :=
  fun (A c κ H : Real) (hA : @LE.le.{0} Real Real.instLE ec30303_784_1_134 A) (hc : @LE.le.{0} Real Real.instLE ec30303_784_1_27 c) (hκ : @LE.le.{0} Real Real.instLE κ (ec30303_784_1_84 (ec30303_784_1_45 (ec30303_784_1_30 A c)))) (hH : @LE.le.{0} Real Real.instLE (ec30303_784_1_45 (ec30303_784_1_30 A c)) H) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.toScale A (ec30303_784_1_49 A) κ H c (ec30303_784_1_222 A c) (ec30303_784_1_228 A c) (ec30303_784_1_349 A c κ H hA hc hκ hH)

theorem ec30303_784_1_352 :
    ∀ (A c κ H : Real), @LE.le.{0} Real Real.instLE ec30303_784_1_134 A → @LE.le.{0} Real Real.instLE ec30303_784_1_27 c → @LE.le.{0} Real Real.instLE κ (ec30303_784_1_84 (ec30303_784_1_45 (ec30303_784_1_30 A c))) → @LE.le.{0} Real Real.instLE (ec30303_784_1_45 (ec30303_784_1_30 A c)) H → ∀ (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented (ec30303_784_1_222 A c) (ec30303_784_1_228 A c) H), Nonempty.{2} OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement :=
  fun (A c κ H : Real) (hA : @LE.le.{0} Real Real.instLE ec30303_784_1_134 A) (hc : @LE.le.{0} Real Real.instLE ec30303_784_1_27 c) (hκ : @LE.le.{0} Real Real.instLE κ (ec30303_784_1_84 (ec30303_784_1_45 (ec30303_784_1_30 A c)))) (hH : @LE.le.{0} Real Real.instLE (ec30303_784_1_45 (ec30303_784_1_30 A c)) H) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.nonempty_jetAgreement (ec30303_784_1_222 A c) (ec30303_784_1_228 A c) H (ec30303_784_1_350 A c κ H hA hc hκ hH)

theorem ec30303_784_1_353 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.NoJetAgreement → ∀ (A c κ H : Real), @LE.le.{0} Real Real.instLE ec30303_784_1_134 A → @LE.le.{0} Real Real.instLE ec30303_784_1_27 c → @LE.le.{0} Real Real.instLE κ (ec30303_784_1_84 (ec30303_784_1_45 (ec30303_784_1_30 A c))) → @LE.le.{0} Real Real.instLE (ec30303_784_1_45 (ec30303_784_1_30 A c)) H → ∀ (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented (ec30303_784_1_222 A c) (ec30303_784_1_228 A c) H), False :=
  fun (no : OAI.NumberTheory.EffectiveVojta.Obstruction.NoJetAgreement) (A c κ H : Real) (hA : @LE.le.{0} Real Real.instLE ec30303_784_1_134 A) (hc : @LE.le.{0} Real Real.instLE ec30303_784_1_27 c) (hκ : @LE.le.{0} Real Real.instLE κ (ec30303_784_1_84 (ec30303_784_1_45 (ec30303_784_1_30 A c)))) (hH : @LE.le.{0} Real Real.instLE (ec30303_784_1_45 (ec30303_784_1_30 A c)) H) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented (ec30303_784_1_222 A c) (ec30303_784_1_228 A c) H) ↦ @Nonempty.casesOn.{2} OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement (fun (x : Nonempty.{2} OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ False) (ec30303_784_1_352 A c κ H hA hc hκ hH a) fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ no g

end OAI.NumberTheory.EffectiveVojta.Jacobian
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_HermiteCost
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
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
@[reducible] noncomputable def ec85815_4185_1_167 :
    Nat :=
  ec85815_4185_1_165 (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_209 :
    Nat :=
  ec85815_4185_1_165 ec85815_4185_1_118

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_210 :
    Nat :=
  ec85815_4185_1_165 ec85815_4185_1_122

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_213 :
    Nat :=
  ec85815_4185_1_165 ec85815_4185_1_124

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_223 :
    Nat :=
  ec85815_4185_1_165 ec85815_4185_1_138

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_240 :
    Nat :=
  ec85815_4185_1_165 ec85815_4185_1_153

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_244 :
    Nat :=
  ec85815_4185_1_165 ec85815_4185_1_154

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_249 :
    Nat :=
  ec85815_4185_1_165 ec85815_4185_1_157

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_254 :
    Nat :=
  ec85815_4185_1_165 ec85815_4185_1_160

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_259 :
    Nat :=
  ec85815_4185_1_165 ec85815_4185_1_163

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_287 :
    Nat :=
  Nat.add ec85815_4185_1_210 ec85815_4185_1_213

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_303 :
    Nat :=
  Nat.add ec85815_4185_1_243 ec85815_4185_1_209

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_306 :
    Nat :=
  ec85815_4185_1_15 ec85815_4185_1_303

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_316 :
    Nat :=
  Nat.add ec85815_4185_1_240 ec85815_4185_1_244

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_317 :
    Nat :=
  Nat.add ec85815_4185_1_223 ec85815_4185_1_259

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_319 :
    Nat :=
  Nat.add ec85815_4185_1_241 ec85815_4185_1_249

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_323 :
    Nat :=
  ec85815_4185_1_15 ec85815_4185_1_319

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_328 :
    Nat :=
  Nat.add ec85815_4185_1_252 ec85815_4185_1_254

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_329 :
    Nat :=
  ec85815_4185_1_15 ec85815_4185_1_328

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_336 :
    Nat :=
  Nat.add ec85815_4185_1_207 ec85815_4185_1_287

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_338 :
    Nat :=
  ec85815_4185_1_15 ec85815_4185_1_336

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_342 :
    Nat :=
  Nat.add ec85815_4185_1_238 ec85815_4185_1_316

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_345 :
    Nat :=
  Nat.add ec85815_4185_1_250 ec85815_4185_1_317

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_346 :
    Nat :=
  ec85815_4185_1_15 ec85815_4185_1_345

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_354 :
    Nat :=
  Nat.add ec85815_4185_1_323 ec85815_4185_1_306

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_366 :
    Nat :=
  Nat.add ec85815_4185_1_338 ec85815_4185_1_346

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_376 :
    Nat :=
  Nat.add ec85815_4185_1_329 ec85815_4185_1_366

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_16 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_18 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_23 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_24 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2213444) (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_27 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_28 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10725960) (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_29 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 726801716504156333752000) (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_32 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_36 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_45 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_47 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4531024) (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_63 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) ec85815_4452_1_36

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_64 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 368934881474191032361800) ec85815_4452_1_2

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_67 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec85815_4452_1_16

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_70 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) ec85815_4452_1_7

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_71 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec85815_4452_1_27

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_74 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 967140655691703339871371312) ec85815_4452_1_3

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_77 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10725960) ec85815_4452_1_28

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_78 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) ec85815_4452_1_23

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_81 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4531024) ec85815_4452_1_47

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_83 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec85815_4452_1_32

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_84 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2213444) ec85815_4452_1_24

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_86 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) ec85815_4452_1_4

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_87 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) ec85815_4452_1_18

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_89 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec85815_4452_1_45

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_90 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 726801716504156333752000) ec85815_4452_1_29

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_130 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 726801716504156333752000) ec85815_4452_1_90

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_132 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) ec85815_4452_1_87

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_140 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) ec85815_4452_1_65

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_146 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec85815_4452_1_67

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_148 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) ec85815_4452_1_63

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_156 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) (nat_lit 1) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16))

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_158 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 967140655691703339871371312) ec85815_4452_1_74

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_160 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 368934881474191032361800) ec85815_4452_1_64

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_162 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec85815_4452_1_83

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end


