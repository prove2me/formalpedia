-- Prove2me | Definitions.hex_54.hex_2a.Def_OAIQ844VE431
-- name    : OAIQ844VE431
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T23:31:03.093754+00:00
-- url     : https://prove2.me/theorems/542a9c0f-3638-5429-9c66-57213b5e48f3
-- title:
--   Definitions bundle OAIQ844VE431 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 412 declarations of OpenAI's Lean: 354 definitions and 58 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_122`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_123`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_127`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_129`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_131`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_136`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_141`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_143`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_146`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_147`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_148`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_151`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_155`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_157`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_161`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_162`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_163`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_167`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_168`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_172`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_175`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_178`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_179`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_180`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_185`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_190`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_196`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_202`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_204`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_209`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_219`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_223`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_231`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_235`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_243`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_245`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_247`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_248`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_258`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_260` and 314 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_GluingCorrection`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/GluingCorrection.lean), [`EffectiveVojta_Obstruction_HermiteCost`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/HermiteCost.lean), [`EffectiveVojta_Obstruction_PaddedPath`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/PaddedPath.lean), [`EffectiveVojta_Obstruction_SmallMasks`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/SmallMasks.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE422`, `OAIQ844VE423`, `OAIQ844VE424`, `OAIQ844VE425` and `OAIQ844VE426` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE434`, `OAIQ844VE435`, `OAIQ844VE436` and `OAIQ844VE437`.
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
import Definitions.hex_dc.hex_d1.Def_OAIQ844VE422
import Definitions.hex_7c.hex_36.Def_OAIQ844VE423
import Definitions.hex_49.hex_5b.Def_OAIQ844VE424
import Definitions.hex_db.hex_80.Def_OAIQ844VE425
import Definitions.hex_f7.hex_86.Def_OAIQ844VE426

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_GluingCorrection
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instModuleR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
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
theorem ec73929_6895_1_1361 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) {D E : Real} {α : Type} (inst : Fintype.{0} α) {F : α → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))}, (∀ (i : α), @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_6895_1_39 B K H a) p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) D E (F i)) → @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_6895_1_39 B K H a) p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) D E (@Finset.sum.{0, 0} α (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@AddMonoidAlgebra.instAddCommMonoid.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p)))) (@Finset.univ.{0} α inst) fun (i : α) ↦ F i) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ @ec73929_6895_1_1267 B K H a p

omit g [Fact p.Prime] in
theorem ec73929_6895_1_1372 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) {a₁ a₂ : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p)} (f : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) → Prop), @Eq.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p)) a₁ a₂ → @Eq.{1} Prop (f a₁) (f a₂) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ @ec73929_6895_1_1259 B K H a p

omit g [Fact p.Prime] in
theorem ec73929_6895_1_1375 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) {D E : Real} {f : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))}, @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_6895_1_39 B K H a) p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) D E f → @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p)) (@OAI.NumberTheory.ABC.Witt.wt.{0} (ec73929_6895_1_39 B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) p) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) D (@Nat.cast.{0} Real Real.instNatCast (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.lastWeight p (ec73929_6895_1_39 B K H a)))) f :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ @ec73929_6895_1_1270 B K H a p

omit g [Fact p.Prime] in
theorem ec73929_6895_1_1379 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)), @AddMonoidHomClass.{0, 0, 0} (@AlgHom.{0, 0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p)) (ZMod p) (ec73929_6895_1_35 p) (ec73929_6895_1_143 B K H a p) (ec73929_6895_1_55 p) (ec73929_6895_1_166 B K H a p) (ec73929_6895_1_54 p)) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p)) (ZMod p) (@AddZeroClass.toAddZero.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p)) (@AddMonoid.toAddZeroClass.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p)) (@AddCommMonoid.toAddMonoid.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p)) (@NonUnitalNonAssocSemiring.toAddCommMonoid.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p)) (ec73929_6895_1_185 B K H a p))))) (@AddZeroClass.toAddZero.{0} (ZMod p) (@AddMonoid.toAddZeroClass.{0} (ZMod p) (ec73929_6895_1_11 p (@NonUnitalNonAssocSemiring.toAddCommMonoid.{0} (ZMod p) (ec73929_6895_1_88 p ec_h0))))) (ec73929_6895_1_196 B K H a p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1288 B K H a p ec_h0

omit g [Fact p.Prime] in
theorem ec73929_6895_1_1391 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) {p_1 : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → Prop} (w : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)), p_1 w → @Exists.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) p_1 :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ @ec73929_6895_1_1289 B K H a p ec_h0

omit g [Fact p.Prime] in
theorem ec73929_6895_1_1394 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) {a₁ a₂ : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)} (f : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → Prop), @Eq.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) a₁ a₂ → @Eq.{1} Prop (f a₁) (f a₂) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ @ec73929_6895_1_1285 B K H a p ec_h0

omit g [Fact p.Prime] in
theorem ec73929_6895_1_1402 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)), @NonUnitalAlgHomClass.{0, 0, 0, 0} (@AlgHom.{0, 0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (ec73929_6895_1_59 p ec_h0) (ec73929_6895_1_155 B K H a p ec_h0) (ec73929_6895_1_151 B K H a p ec_h0) (ec73929_6895_1_181 B K H a p ec_h0) (ec73929_6895_1_178 B K H a p ec_h0)) (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@Semiring.toMonoid.{0} (ZMod p) (@CommSemiring.toSemiring.{0} (ZMod p) (ec73929_6895_1_59 p ec_h0))) (@NonAssocSemiring.toNonUnitalNonAssocSemiring.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@Semiring.toNonAssocSemiring.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (ec73929_6895_1_155 B K H a p ec_h0))) (@NonAssocSemiring.toNonUnitalNonAssocSemiring.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@Semiring.toNonAssocSemiring.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (ec73929_6895_1_151 B K H a p ec_h0))) (@Module.toDistribMulAction.{0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@CommSemiring.toSemiring.{0} (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@Semiring.toAddCommMonoid.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (ec73929_6895_1_155 B K H a p ec_h0)) (@Algebra.toModule.{0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (ec73929_6895_1_59 p ec_h0) (ec73929_6895_1_155 B K H a p ec_h0) (ec73929_6895_1_181 B K H a p ec_h0))) (@Module.toDistribMulAction.{0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@CommSemiring.toSemiring.{0} (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@Semiring.toAddCommMonoid.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (ec73929_6895_1_151 B K H a p ec_h0)) (@Algebra.toModule.{0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (ec73929_6895_1_59 p ec_h0) (ec73929_6895_1_151 B K H a p ec_h0) (ec73929_6895_1_178 B K H a p ec_h0))) (ec73929_6895_1_210 B K H a p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1302 B K H a p ec_h0

omit g [Fact p.Prime] in
theorem ec73929_6895_1_1461 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) {a₁ a₂ : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p)} (f : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) → Prop), @Eq.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p)) a₁ a₂ → @Eq.{1} Prop (f a₁) (f a₂) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ @ec73929_6895_1_1372 B K H a p

omit g [Fact p.Prime] in
theorem ec73929_6895_1_1465 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) {D E : Real} {α : Type} (inst : Fintype.{0} α) {F : α → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))}, (∀ (i : α), @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_6895_1_39 B K H a) p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) D E (F i)) → @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_6895_1_39 B K H a) p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) D E (@Finset.sum.{0, 0} α (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@AddMonoidAlgebra.instAddCommMonoid.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p)))) (@Finset.univ.{0} α inst) fun (i : α) ↦ F i) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ @ec73929_6895_1_1361 B K H a p

omit g [Fact p.Prime] in
theorem ec73929_6895_1_1469 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) {D E : Real} {f : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))}, @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_6895_1_39 B K H a) p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) D E f → @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p)) (@OAI.NumberTheory.ABC.Witt.wt.{0} (ec73929_6895_1_39 B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) p) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) D (@Nat.cast.{0} Real Real.instNatCast (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.lastWeight p (ec73929_6895_1_39 B K H a)))) f :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ @ec73929_6895_1_1375 B K H a p

omit g [Fact p.Prime] in
theorem ec73929_6895_1_1477 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) {p_1 : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → Prop} (w : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)), p_1 w → @Exists.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) p_1 :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ @ec73929_6895_1_1391 B K H a p ec_h0

omit g [Fact p.Prime] in
theorem ec73929_6895_1_1479 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)), @NonUnitalAlgHomClass.{0, 0, 0, 0} (@AlgHom.{0, 0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (ec73929_6895_1_59 p ec_h0) (ec73929_6895_1_155 B K H a p ec_h0) (ec73929_6895_1_151 B K H a p ec_h0) (ec73929_6895_1_181 B K H a p ec_h0) (ec73929_6895_1_178 B K H a p ec_h0)) (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@Semiring.toMonoid.{0} (ZMod p) (@CommSemiring.toSemiring.{0} (ZMod p) (ec73929_6895_1_59 p ec_h0))) (@NonAssocSemiring.toNonUnitalNonAssocSemiring.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@Semiring.toNonAssocSemiring.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (ec73929_6895_1_155 B K H a p ec_h0))) (@NonAssocSemiring.toNonUnitalNonAssocSemiring.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@Semiring.toNonAssocSemiring.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (ec73929_6895_1_151 B K H a p ec_h0))) (@Module.toDistribMulAction.{0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@CommSemiring.toSemiring.{0} (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@Semiring.toAddCommMonoid.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (ec73929_6895_1_155 B K H a p ec_h0)) (@Algebra.toModule.{0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (ec73929_6895_1_59 p ec_h0) (ec73929_6895_1_155 B K H a p ec_h0) (ec73929_6895_1_181 B K H a p ec_h0))) (@Module.toDistribMulAction.{0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@CommSemiring.toSemiring.{0} (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@Semiring.toAddCommMonoid.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (ec73929_6895_1_151 B K H a p ec_h0)) (@Algebra.toModule.{0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (ec73929_6895_1_59 p ec_h0) (ec73929_6895_1_151 B K H a p ec_h0) (ec73929_6895_1_178 B K H a p ec_h0))) (ec73929_6895_1_210 B K H a p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1402 B K H a p ec_h0

omit g [Fact p.Prime] in
theorem ec73929_6895_1_1487 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)), @AddMonoidHomClass.{0, 0, 0} (@AlgHom.{0, 0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p)) (ZMod p) (ec73929_6895_1_35 p) (ec73929_6895_1_143 B K H a p) (ec73929_6895_1_55 p) (ec73929_6895_1_166 B K H a p) (ec73929_6895_1_54 p)) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p)) (ZMod p) (@AddZeroClass.toAddZero.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p)) (@AddMonoid.toAddZeroClass.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p)) (@AddCommMonoid.toAddMonoid.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p)) (@NonUnitalNonAssocSemiring.toAddCommMonoid.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p)) (ec73929_6895_1_185 B K H a p))))) (@AddZeroClass.toAddZero.{0} (ZMod p) (@AddMonoid.toAddZeroClass.{0} (ZMod p) (ec73929_6895_1_11 p (@NonUnitalNonAssocSemiring.toAddCommMonoid.{0} (ZMod p) (ec73929_6895_1_88 p ec_h0))))) (ec73929_6895_1_196 B K H a p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1379 B K H a p ec_h0

omit g [Fact p.Prime] in
theorem ec73929_6895_1_1500 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) {a₁ a₂ : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)} (f : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → Prop), @Eq.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) a₁ a₂ → @Eq.{1} Prop (f a₁) (f a₂) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ @ec73929_6895_1_1394 B K H a p ec_h0

omit g [Fact p.Prime] in
theorem ec73929_6895_1_1564 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) {a₁ a₂ : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p)} (f : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) → Prop), @Eq.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p)) a₁ a₂ → @Eq.{1} Prop (f a₁) (f a₂) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ @ec73929_6895_1_1461 B K H a p

omit g [Fact p.Prime] in
theorem ec73929_6895_1_1569 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) {D E : Real} {f : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))}, @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_6895_1_39 B K H a) p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) D E f → @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p)) (@OAI.NumberTheory.ABC.Witt.wt.{0} (ec73929_6895_1_39 B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) p) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) D (@Nat.cast.{0} Real Real.instNatCast (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.lastWeight p (ec73929_6895_1_39 B K H a)))) f :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ @ec73929_6895_1_1469 B K H a p

omit g [Fact p.Prime] in
theorem ec73929_6895_1_1575 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) {D E : Real} {α : Type} (inst : Fintype.{0} α) {F : α → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))}, (∀ (i : α), @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_6895_1_39 B K H a) p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) D E (F i)) → @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_6895_1_39 B K H a) p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) D E (@Finset.sum.{0, 0} α (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@AddMonoidAlgebra.instAddCommMonoid.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p)))) (@Finset.univ.{0} α inst) fun (i : α) ↦ F i) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ @ec73929_6895_1_1465 B K H a p

omit g [Fact p.Prime] in
theorem ec73929_6895_1_1586 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) {p_1 : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → Prop} (w : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)), p_1 w → @Exists.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) p_1 :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ @ec73929_6895_1_1477 B K H a p ec_h0

omit g [Fact p.Prime] in
theorem ec73929_6895_1_1588 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)), @NonUnitalAlgHomClass.{0, 0, 0, 0} (@AlgHom.{0, 0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (ec73929_6895_1_59 p ec_h0) (ec73929_6895_1_155 B K H a p ec_h0) (ec73929_6895_1_151 B K H a p ec_h0) (ec73929_6895_1_181 B K H a p ec_h0) (ec73929_6895_1_178 B K H a p ec_h0)) (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@Semiring.toMonoid.{0} (ZMod p) (@CommSemiring.toSemiring.{0} (ZMod p) (ec73929_6895_1_59 p ec_h0))) (@NonAssocSemiring.toNonUnitalNonAssocSemiring.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@Semiring.toNonAssocSemiring.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (ec73929_6895_1_155 B K H a p ec_h0))) (@NonAssocSemiring.toNonUnitalNonAssocSemiring.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@Semiring.toNonAssocSemiring.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (ec73929_6895_1_151 B K H a p ec_h0))) (@Module.toDistribMulAction.{0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@CommSemiring.toSemiring.{0} (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@Semiring.toAddCommMonoid.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (ec73929_6895_1_155 B K H a p ec_h0)) (@Algebra.toModule.{0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (ec73929_6895_1_59 p ec_h0) (ec73929_6895_1_155 B K H a p ec_h0) (ec73929_6895_1_181 B K H a p ec_h0))) (@Module.toDistribMulAction.{0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@CommSemiring.toSemiring.{0} (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@Semiring.toAddCommMonoid.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (ec73929_6895_1_151 B K H a p ec_h0)) (@Algebra.toModule.{0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (ec73929_6895_1_59 p ec_h0) (ec73929_6895_1_151 B K H a p ec_h0) (ec73929_6895_1_178 B K H a p ec_h0))) (ec73929_6895_1_210 B K H a p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1479 B K H a p ec_h0

omit g [Fact p.Prime] in
theorem ec73929_6895_1_1589 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)), @AddMonoidHomClass.{0, 0, 0} (@AlgHom.{0, 0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p)) (ZMod p) (ec73929_6895_1_35 p) (ec73929_6895_1_143 B K H a p) (ec73929_6895_1_55 p) (ec73929_6895_1_166 B K H a p) (ec73929_6895_1_54 p)) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p)) (ZMod p) (@AddZeroClass.toAddZero.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p)) (@AddMonoid.toAddZeroClass.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p)) (@AddCommMonoid.toAddMonoid.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p)) (@NonUnitalNonAssocSemiring.toAddCommMonoid.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p)) (ec73929_6895_1_185 B K H a p))))) (@AddZeroClass.toAddZero.{0} (ZMod p) (@AddMonoid.toAddZeroClass.{0} (ZMod p) (ec73929_6895_1_11 p (@NonUnitalNonAssocSemiring.toAddCommMonoid.{0} (ZMod p) (ec73929_6895_1_88 p ec_h0))))) (ec73929_6895_1_196 B K H a p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1487 B K H a p ec_h0

omit g [Fact p.Prime] in
theorem ec73929_6895_1_1610 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) {a₁ a₂ : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)} (f : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → Prop), @Eq.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) a₁ a₂ → @Eq.{1} Prop (f a₁) (f a₂) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ @ec73929_6895_1_1500 B K H a p ec_h0

end Augmented

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_HermiteCost
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instLattice _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderZ _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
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

@[reducible] noncomputable def ec85815_2805_1_337 :
    Nat :=
  Nat.add ec85815_2805_1_206 ec85815_2805_1_226

@[reducible] noncomputable def ec85815_2805_1_345 :
    Nat :=
  ec85815_2805_1_22 ec85815_2805_1_337

@[reducible] noncomputable def ec85815_2805_1_365 :
    Nat :=
  ec85815_2805_1_6 ec85815_2805_1_359

@[reducible] noncomputable def ec85815_2805_1_473 :
    Nat :=
  Nat.add ec85815_2805_1_345 ec85815_2805_1_365

@[reducible] noncomputable def ec85815_2805_1_547 :
    Nat :=
  Nat.add ec85815_2805_1_473 ec85815_2805_1_528

@[reducible] noncomputable def ec85815_2805_1_596 :
    Nat :=
  Nat.add ec85815_2805_1_547 ec85815_2805_1_561

theorem ec85815_2805_1_744 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_2805_1_570 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec85815_2805_1_2 f)) ec85815_2805_1_226 → @Eq.{1} Real (ec85815_2805_1_117 f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec85815_2805_1_2 f)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_570 P f) (Nat.add ec85815_2805_1_206 ec85815_2805_1_226) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_575 P f (ec85815_2805_1_117 f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec85815_2805_1_2 f)) ec85815_2805_1_206 ec85815_2805_1_226 (ec85815_2805_1_734 P f)

theorem ec85815_2805_1_837 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_570 P f) (Nat.mul (Nat.succ (nat_lit 98784247807999)) ec85815_2805_1_359) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_578 P f ec85815_2805_1_359 Bool.false (nat_lit 98784247807999) (ec85815_2805_1_831 P f)

theorem ec85815_2805_1_858 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @Eq.{1} Real (ec85815_2805_1_117 f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec85815_2805_1_2 f)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_570 P f) (Nat.add ec85815_2805_1_206 ec85815_2805_1_226) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_744 P f (ec85815_2805_1_723 P f)

theorem ec85815_2805_1_859 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_570 P f) (Nat.add ec85815_2805_1_206 ec85815_2805_1_226) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_858 P f (ec85815_2805_1_11 f ec85815_2805_1_39 (@Eq.refl.{1} Bool Bool.true)).2.2.1

theorem ec85815_2805_1_864 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_570 P f) (Nat.mul (Nat.succ (nat_lit 655359)) ec85815_2805_1_337) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_578 P f ec85815_2805_1_337 Bool.false (nat_lit 655359) (ec85815_2805_1_859 P f)

theorem ec85815_2805_1_866 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_570 P f) ec85815_2805_1_365 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_570 P f) (Nat.add ec85815_2805_1_345 ec85815_2805_1_365) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_577 P f ec85815_2805_1_345 ec85815_2805_1_365 Bool.false Bool.false (ec85815_2805_1_864 P f)

theorem ec85815_2805_1_984 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_570 P f) (Nat.add ec85815_2805_1_345 ec85815_2805_1_365) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_866 P f (ec85815_2805_1_837 P f)

theorem ec85815_2805_1_987 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_570 P f) ec85815_2805_1_528 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_570 P f) (Nat.add ec85815_2805_1_473 ec85815_2805_1_528) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_577 P f ec85815_2805_1_473 ec85815_2805_1_528 Bool.false Bool.false (ec85815_2805_1_984 P f)

theorem ec85815_2805_1_1063 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_570 P f) (Nat.add ec85815_2805_1_473 ec85815_2805_1_528) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_987 P f (ec85815_2805_1_1026 P f)

theorem ec85815_2805_1_1065 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_570 P f) ec85815_2805_1_561 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_570 P f) (Nat.add ec85815_2805_1_547 ec85815_2805_1_561) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_577 P f ec85815_2805_1_547 ec85815_2805_1_561 Bool.false Bool.true (ec85815_2805_1_1063 P f)

theorem ec85815_2805_1_1078 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_570 P f) (Nat.add ec85815_2805_1_547 ec85815_2805_1_561) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ ec85815_2805_1_1065 P f (ec85815_2805_1_1071 P f hf)

theorem ec85815_2805_1_1086 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → Not (@LE.le.{0} Real Real.instLE (ec85815_2805_1_253 f) (ec85815_2805_1_200 f)) → False :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) (h : Not (@LE.le.{0} Real Real.instLE (ec85815_2805_1_253 f) (ec85815_2805_1_200 f))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 20022506820730976) ec85815_2805_1_190 (ec85815_2805_1_563 P f) (Nat.add ec85815_2805_1_593 ec85815_2805_1_596) (ec85815_2805_1_1085 P f ec85815_2805_1_593 ec85815_2805_1_596 Bool.true Bool.true (ec85815_2805_1_1085 P f ec85815_2805_1_543 ec85815_2805_1_562 Bool.true Bool.true (ec85815_2805_1_855 P f (ec85815_2805_1_882 P f (ec85815_2805_1_1085 P f ec85815_2805_1_378 ec85815_2805_1_412 Bool.true Bool.false (ec85815_2805_1_798 P f (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec85815_2805_1_253 f) (ec85815_2805_1_200 f) h)) (ec85815_2805_1_740 P f)))) (ec85815_2805_1_1052 P f)) (ec85815_2805_1_1078 P f hf)) (@Eq.refl.{1} Bool Bool.true)

theorem ec85815_2805_1_1087 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → @LE.le.{0} Real Real.instLE (ec85815_2805_1_253 f) (ec85815_2805_1_200 f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ @Classical.byContradiction (@LE.le.{0} Real Real.instLE (ec85815_2805_1_253 f) (ec85815_2805_1_200 f)) (ec85815_2805_1_1086 P f hf)

theorem ec85815_2805_1_1088 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → And (@LE.le.{0} Real Real.instLE (ec85815_2805_1_234 P f C) (ec85815_2805_1_191 P f C)) (@LE.le.{0} Real Real.instLE (ec85815_2805_1_191 P f C) (ec85815_2805_1_160 P f C)) → And (@LE.le.{0} Real Real.instLE (ec85815_2805_1_253 f) (ec85815_2805_1_200 f)) (And (@LE.le.{0} Real Real.instLE (ec85815_2805_1_234 P f C) (ec85815_2805_1_191 P f C)) (@LE.le.{0} Real Real.instLE (ec85815_2805_1_191 P f C) (ec85815_2805_1_160 P f C))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ @And.intro (@LE.le.{0} Real Real.instLE (ec85815_2805_1_253 f) (ec85815_2805_1_200 f)) (And (@LE.le.{0} Real Real.instLE (ec85815_2805_1_234 P f C) (ec85815_2805_1_191 P f C)) (@LE.le.{0} Real Real.instLE (ec85815_2805_1_191 P f C) (ec85815_2805_1_160 P f C))) (ec85815_2805_1_1087 P f hf)

theorem ec85815_2805_1_1107 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → And (@LE.le.{0} Real Real.instLE (ec85815_2805_1_253 f) (ec85815_2805_1_200 f)) (And (@LE.le.{0} Real Real.instLE (ec85815_2805_1_234 P f C) (ec85815_2805_1_191 P f C)) (@LE.le.{0} Real Real.instLE (ec85815_2805_1_191 P f C) (ec85815_2805_1_160 P f C))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ ec85815_2805_1_1088 P f C hf (ec85815_2805_1_1106 P f C hf)

theorem ec85815_2805_1_1108 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → And (@LE.le.{0} Real Real.instLE (ec85815_2805_1_199 f) (ec85815_2805_1_253 f)) (And (@LE.le.{0} Real Real.instLE (ec85815_2805_1_253 f) (ec85815_2805_1_200 f)) (And (@LE.le.{0} Real Real.instLE (ec85815_2805_1_234 P f C) (ec85815_2805_1_191 P f C)) (@LE.le.{0} Real Real.instLE (ec85815_2805_1_191 P f C) (ec85815_2805_1_160 P f C)))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ @And.intro (@LE.le.{0} Real Real.instLE (ec85815_2805_1_199 f) (ec85815_2805_1_253 f)) (And (@LE.le.{0} Real Real.instLE (ec85815_2805_1_253 f) (ec85815_2805_1_200 f)) (And (@LE.le.{0} Real Real.instLE (ec85815_2805_1_234 P f C) (ec85815_2805_1_191 P f C)) (@LE.le.{0} Real Real.instLE (ec85815_2805_1_191 P f C) (ec85815_2805_1_160 P f C)))) ((by have ec_h := (@Nat.le_ceil.{0} Real Real.semiring Real.linearOrder ec85815_2805_1_37 (ec85815_2805_1_199 f)); (try unfold Preorder.toLE PartialOrder.toPreorder AddMonoidWithOne.toNatCast AddCommMonoidWithOne.toAddMonoidWithOne NonAssocSemiring.toAddCommMonoidWithOne Semiring.toNonAssocSemiring at ec_h); exact ec_h)) (ec85815_2805_1_1107 P f C hf)

theorem ec85815_2805_1_1109 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Count P C f (ec85815_2805_1_244 f) (ec85815_2805_1_184 P f C) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ (by have ec_h := (ec85815_2805_1_1108 P f C hf); (try unfold LE.le at ec_h); exact ec_h)

theorem ec85815_2805_1_1110 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → @Exists.{1} Nat fun (ν : Nat) ↦ @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Count P C f (ec85815_2805_1_244 f) ν :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ @Exists.intro.{1} Nat (fun (ν : Nat) ↦ @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Count P C f (ec85815_2805_1_244 f) ν) (ec85815_2805_1_184 P f C) (ec85815_2805_1_1109 P f C hf)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma counts (C : Setup P) (hf : InterpolationScale P f) : ∃ m ν, Count C f m ν := by
  exact (@Exists.intro Nat (fun (m : Nat) ↦ @Exists Nat fun (ν : Nat) ↦ @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Count P C f m ν) (ec85815_2805_1_244 f) (ec85815_2805_1_1110 P f C hf))

variable (hf : InterpolationScale P f) (hc : Count C f m ν)
include hf hc

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_111 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48883067041668) ec85815_3236_1_80

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_130 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48883067041668) ec85815_3236_1_111

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_134 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22915844) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22915844) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22915844) (nat_lit 1) ec85815_3236_1_62 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 22915844))

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_147 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48883067041668) ec85815_3236_1_130

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_151 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22915844) ec85815_3236_1_131

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_157 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22915844) ec85815_3236_1_151

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_158 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48883067041668) ec85815_3236_1_147

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_165 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48883067041668) ec85815_3236_1_158

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_167 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22915844) ec85815_3236_1_157

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_179 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48883067041668) ec85815_3236_1_165

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_181 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22915844) ec85815_3236_1_167

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_197 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22915844) ec85815_3236_1_181

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_198 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48883067041668) ec85815_3236_1_179

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_220 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48883067041668) ec85815_3236_1_198

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_222 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22915844) ec85815_3236_1_197

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_229 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22915844) ec85815_3236_1_222

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_233 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48883067041668) ec85815_3236_1_220

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_235 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1)) :=
  fun (f : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) (nat_lit 1) (ec85815_3236_1_200 f) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44))

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_238 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48883067041668) ec85815_3236_1_233

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_241 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22915844) ec85815_3236_1_229

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_248 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22915844) ec85815_3236_1_241

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_249 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48883067041668) ec85815_3236_1_238

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_252 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48883067041668) ec85815_3236_1_249

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_256 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22915844) ec85815_3236_1_248

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_258 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48883067041668) ec85815_3236_1_252

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_259 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22915844) ec85815_3236_1_256

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_268 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48883067041668) ec85815_3236_1_258

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_271 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22915844) ec85815_3236_1_259

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_273 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_21 (ec85815_3236_1_253 P C f) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_274 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_3236_1_79 ec85815_3236_1_62 (ec85815_3236_1_223 P)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_276 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec85815_3236_1_270 P C)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_277 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1337128461708882217980) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1337128461708882217980) ec85815_3236_1_1) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1337128461708882217980) ec85815_3236_1_1 ec85815_3236_1_199 ec85815_3236_1_132

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_279 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22915844) ec85815_3236_1_271

omit hf hc in
theorem ec85815_3236_1_280 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec85815_3236_1_274 P) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_3236_1_274 P) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec85815_3236_1_274 P)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_281 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48883067041668) ec85815_3236_1_268

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_282 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22915844) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22915844) ec85815_3236_1_26) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22915844) ec85815_3236_1_26 ec85815_3236_1_199 ec85815_3236_1_134

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_283 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_3236_1_0 (ec85815_3236_1_267 P)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_284 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_3236_1_274 P)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_286 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48883067041668) ec85815_3236_1_281

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_287 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22915844) ec85815_3236_1_279

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_288 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_3236_1_283 P)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_289 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) (nat_lit 1) (ec85815_3236_1_270 P C) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20))

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_290 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48883067041668) ec85815_3236_1_286

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_292 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) ec85815_3236_1_4) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) ec85815_3236_1_4 ec85815_3236_1_232 ec85815_3236_1_129

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_293 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22915844) ec85815_3236_1_287

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_294 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22915844) ec85815_3236_1_293

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_295 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_3236_1_79 (ec85815_3236_1_274 P)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_297 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48883067041668) ec85815_3236_1_290

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_298 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48883067041668) ec85815_3236_1_297

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_299 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22915844) ec85815_3236_1_294

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_301 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_3236_1_298

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_302 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_3236_1_298

omit hf hc in
theorem ec85815_3236_1_305 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) ec85815_3236_1_178 (ec85815_3236_1_211 P)) (ec85815_3236_1_211 P) Bool.false (nat_lit 2) (nat_lit 1) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec85815_3236_1_178 (ec85815_3236_1_211 P) Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2))

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_306 :
    Nat :=
  ec85815_3236_1_302 (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_307 :
    Nat :=
  ec85815_3236_1_301 (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_309 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22915844) ec85815_3236_1_299

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_310 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_230 f (ec85815_3236_1_211 P)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_312 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec85815_3236_1_51 ec85815_3236_1_292

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_313 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_3236_1_79 ec85815_3236_1_178 (ec85815_3236_1_211 P)

omit hf hc in
theorem ec85815_3236_1_314 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec85815_3236_1_51 ec85815_3236_1_292 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec85815_3236_1_51 ec85815_3236_1_292) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_3236_1_51 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4000004) ec85815_3236_1_51 ec85815_3236_1_292

omit hf hc in
theorem ec85815_3236_1_315 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec85815_3236_1_51 ec85815_3236_1_292 ec85815_3236_1_51 ec85815_3236_1_292 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4000004) ec85815_3236_1_51 ec85815_3236_1_292

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_316 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_3236_1_79 ec85815_3236_1_184 (ec85815_3236_1_208 P)

omit hf hc in
theorem ec85815_3236_1_317 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec85815_3236_1_51 ec85815_3236_1_292 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec85815_3236_1_51 ec85815_3236_1_292) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_3236_1_51 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4000004) ec85815_3236_1_51 ec85815_3236_1_292

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_319 :
    Nat :=
  ec85815_3236_1_301 ec85815_3236_1_20

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_320 :
    Nat :=
  Nat.add (nat_lit 0) ec85815_3236_1_306

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_323 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22915844) ec85815_3236_1_309

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_324 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_3236_1_295 P ec85815_3236_1_62

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_325 :
    Nat :=
  ec85815_3236_1_302 ec85815_3236_1_20

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_326 :
    Nat :=
  Nat.mul (nat_lit 69) ec85815_3236_1_307

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_327 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec85815_3236_1_310 P f)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_329 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec85815_3236_1_306

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_330 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_3236_1_316 P)

omit hf hc in
theorem ec85815_3236_1_331 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv.{0} Real Real.instInv (ec85815_3236_1_313 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_3236_1_313 P)))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_3236_1_313 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Inv.inv.{0} Real Real.instInv (ec85815_3236_1_313 P))) (And (@LT.lt.{0} Real Real.instLT (ec85815_3236_1_313 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@Inv.inv.{0} Real Real.instInv (ec85815_3236_1_313 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_3236_1_313 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Inv.inv.{0} Real Real.instInv (ec85815_3236_1_313 P))) (@LE.le.{0} Real Real.instLE (ec85815_3236_1_313 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@Inv.inv.{0} Real Real.instInv (ec85815_3236_1_313 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.false (ec85815_3236_1_313 P)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_332 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_3236_1_313 P)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_333 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22915844) ec85815_3236_1_323

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_334 :
    Nat :=
  ec85815_3236_1_301 ec85815_3236_1_44

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_335 :
    Nat :=
  ec85815_3236_1_302 ec85815_3236_1_44

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_336 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_3236_1_0 (ec85815_3236_1_313 P)

omit hf hc in
theorem ec85815_3236_1_338 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec85815_3236_1_336 P) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_3236_1_336 P) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec85815_3236_1_336 P)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_339 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_21 (ec85815_3236_1_310 P f) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_340 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 3298401861916)) ec85815_3236_1_320

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_342 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22915844) ec85815_3236_1_333

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_343 :
    Nat :=
  ec85815_3236_1_301 ec85815_3236_1_80

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_344 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_3236_1_21 (ec85815_3236_1_313 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_346 :
    Nat :=
  ec85815_3236_1_302 ec85815_3236_1_80

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_347 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_3236_1_336 P)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_350 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22915844) ec85815_3236_1_342

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_351 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_3236_1_79 (ec85815_3236_1_313 P)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_352 :
    Nat :=
  ec85815_3236_1_302 ec85815_3236_1_111

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_353 :
    Nat :=
  ec85815_3236_1_301 ec85815_3236_1_111

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_355 :
    Nat :=
  Nat.mul (nat_lit 100) ec85815_3236_1_346

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_356 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_3236_1_79 (ec85815_3236_1_316 P)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_357 :
    Nat :=
  Nat.mul (nat_lit 594) ec85815_3236_1_343

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_359 :
    Nat :=
  ec85815_3236_1_301 ec85815_3236_1_130

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_361 :
    Nat :=
  ec85815_3236_1_302 ec85815_3236_1_130

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_362 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22915844) ec85815_3236_1_350

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_367 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_3236_1_79 (ec85815_3236_1_336 P)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_371 :
    Nat :=
  ec85815_3236_1_302 ec85815_3236_1_147

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_373 :
    Nat :=
  ec85815_3236_1_301 ec85815_3236_1_147

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_374 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22915844) ec85815_3236_1_362

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_375 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_79 (ec85815_3236_1_253 P C f) ec85815_3236_1_204

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_377 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_3236_1_351 P ec85815_3236_1_62

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_378 :
    Nat :=
  ec85815_3236_1_302 ec85815_3236_1_158

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_380 :
    Nat :=
  ec85815_3236_1_301 ec85815_3236_1_158

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_381 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22915844) ec85815_3236_1_374

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_382 :
    Nat :=
  Nat.mul (nat_lit 6) ec85815_3236_1_373

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_383 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_3236_1_356 P (ec85815_3236_1_73 P C)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_384 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_3236_1_356 P ec85815_3236_1_62

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_387 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_3236_1_375 P C f)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_388 :
    Nat :=
  ec85815_3236_1_302 ec85815_3236_1_165

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_390 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_3236_1_383 P C)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_392 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22915844) ec85815_3236_1_381

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_394 :
    Nat :=
  Nat.mul (nat_lit 3) ec85815_3236_1_378

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_395 :
    Nat :=
  ec85815_3236_1_301 ec85815_3236_1_165

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_396 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_3236_1_367 P ec85815_3236_1_62

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_397 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1337128461708882217980) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1337128461708882217980) ec85815_3236_1_47) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1337128461708882217980) ec85815_3236_1_47 (ec85815_3236_1_188 P) ec85815_3236_1_277

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_398 :
    Nat :=
  ec85815_3236_1_301 ec85815_3236_1_179

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_402 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22915844) ec85815_3236_1_392

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_403 :
    Nat :=
  ec85815_3236_1_302 ec85815_3236_1_179

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_404 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48883067041668) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48883067041668) ec85815_3236_1_20) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48883067041668) ec85815_3236_1_20 (ec85815_3236_1_332 P) ec85815_3236_1_128

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_405 :
    Nat :=
  ec85815_3236_1_301 ec85815_3236_1_198

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_407 :
    Nat :=
  ec85815_3236_1_302 ec85815_3236_1_198

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_408 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22915844) ec85815_3236_1_402

omit hf hc in
theorem ec85815_3236_1_411 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → @LE.le.{0} Real Real.instLE (ec85815_3236_1_263 P) f :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ @And.left (@LE.le.{0} Real Real.instLE (ec85815_3236_1_263 P) f) (@LE.le.{0} Real Real.instLE f (ec85815_3236_1_225 P)) hf

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_414 :
    Nat :=
  ec85815_3236_1_301 ec85815_3236_1_220

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_415 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22915844) ec85815_3236_1_408

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_416 :
    Nat :=
  ec85815_3236_1_302 ec85815_3236_1_220

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_417 :
    Nat :=
  Nat.mul (nat_lit 7) ec85815_3236_1_416

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_418 :
    Nat :=
  ec85815_3236_1_301 ec85815_3236_1_233

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_419 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22915844) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22915844) ec85815_3236_1_45) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22915844) ec85815_3236_1_45 ec85815_3236_1_240 ec85815_3236_1_282

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_420 :
    Nat :=
  Nat.mul (nat_lit 230) ec85815_3236_1_414

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_422 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22915844) ec85815_3236_1_415

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_423 :
    Nat :=
  ec85815_3236_1_302 ec85815_3236_1_233

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_430 :
    Nat :=
  ec85815_3236_1_302 ec85815_3236_1_238

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_432 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_351 P (ec85815_3236_1_168 f)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_433 :
    Nat :=
  ec85815_3236_1_301 ec85815_3236_1_238

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_434 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_3236_1_148 P C (ec85815_3236_1_384 P)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_435 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1337128461708882217980) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1337128461708882217980) ec85815_3236_1_100) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1337128461708882217980) ec85815_3236_1_100 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec85815_3236_1_397 P)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_436 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_3236_1_432 P f)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_443 :
    Nat :=
  ec85815_3236_1_301 ec85815_3236_1_249

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_444 :
    Nat :=
  ec85815_3236_1_302 ec85815_3236_1_249

omit hf hc in
theorem ec85815_3236_1_445 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_3236_1_336 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_3236_1_223 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_3236_1_336 P) (ec85815_3236_1_223 P))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_3236_1_336 P) → @LT.lt.{0} Real Real.instLT (ec85815_3236_1_223 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_3236_1_336 P) (ec85815_3236_1_223 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec85815_3236_1_336 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_3236_1_223 P) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_3236_1_336 P) (ec85815_3236_1_223 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec85815_3236_1_336 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (ec85815_3236_1_223 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_3236_1_336 P) (ec85815_3236_1_223 P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_3236_1_336 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_3236_1_223 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_3236_1_336 P) (ec85815_3236_1_223 P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_3236_1_336 P) → @LE.le.{0} Real Real.instLE (ec85815_3236_1_223 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_3236_1_336 P) (ec85815_3236_1_223 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec85815_3236_1_336 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_3236_1_223 P) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_3236_1_336 P) (ec85815_3236_1_223 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec85815_3236_1_336 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec85815_3236_1_223 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_3236_1_336 P) (ec85815_3236_1_223 P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_3236_1_336 P) → @LE.le.{0} Real Real.instLE (ec85815_3236_1_336 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_3236_1_336 P) (ec85815_3236_1_223 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_3236_1_223 P) → @LE.le.{0} Real Real.instLE (ec85815_3236_1_223 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_3236_1_336 P) (ec85815_3236_1_223 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_3236_1_336 P) (ec85815_3236_1_223 P)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_3236_1_336 P) (ec85815_3236_1_223 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_3236_1_336 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_3236_1_223 P)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_3236_1_336 P) (ec85815_3236_1_223 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_3236_1_336 P) (ec85815_3236_1_223 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_3236_1_336 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_3236_1_223 P)))))))))))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec85815_3236_1_336 P) (ec85815_3236_1_223 P)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_446 :
    Nat :=
  ec85815_3236_1_301 ec85815_3236_1_252

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_447 :
    Nat :=
  ec85815_3236_1_302 ec85815_3236_1_252

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_454 :
    Nat :=
  Nat.mul (nat_lit 6) ec85815_3236_1_443

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_455 :
    Nat :=
  Nat.mul (nat_lit 256) ec85815_3236_1_444

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_457 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec85815_3236_1_22) :=
  fun (f : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) ec85815_3236_1_22 (ec85815_3236_1_311 f) (ec85815_3236_1_235 f)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_458 :
    Nat :=
  ec85815_3236_1_302 ec85815_3236_1_258

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_464 :
    Nat :=
  ec85815_3236_1_301 ec85815_3236_1_258

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_465 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec85815_3236_1_16) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_3236_1_61 (ec85815_3236_1_211 P) (ec85815_3236_1_344 P)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_467 :
    Nat :=
  ec85815_3236_1_301 ec85815_3236_1_268

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_469 :
    Nat :=
  ec85815_3236_1_302 ec85815_3236_1_268

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_471 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_3236_1_367 P (ec85815_3236_1_223 P)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_473 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_120 (ec85815_3236_1_432 P f)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_475 :
    Nat :=
  ec85815_3236_1_301 ec85815_3236_1_281

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_477 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_3236_1_471 P)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_480 :
    Nat :=
  ec85815_3236_1_302 ec85815_3236_1_281

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_483 :
    Nat :=
  ec85815_3236_1_302 ec85815_3236_1_286

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_488 :
    Nat :=
  ec85815_3236_1_301 ec85815_3236_1_286

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_491 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec85815_3236_1_41 (ec85815_3236_1_457 f)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_492 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_230 f (ec85815_3236_1_377 P)

omit hf hc in
theorem ec85815_3236_1_493 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec85815_3236_1_57 (ec85815_3236_1_465 P) ec85815_3236_1_57 (ec85815_3236_1_465 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_3236_1_96 (ec85815_3236_1_465 P)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_494 :
    Nat :=
  ec85815_3236_1_301 ec85815_3236_1_290

omit hf hc in
theorem ec85815_3236_1_496 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec85815_3236_1_57 (ec85815_3236_1_465 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec85815_3236_1_57 (ec85815_3236_1_465 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_3236_1_57 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_3236_1_84 (ec85815_3236_1_465 P)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_500 :
    Nat :=
  Nat.mul (nat_lit 5) ec85815_3236_1_483

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_501 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_3236_1_85 (ec85815_3236_1_465 P)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_502 :
    Nat :=
  ec85815_3236_1_302 ec85815_3236_1_290

omit hf hc in
theorem ec85815_3236_1_503 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec85815_3236_1_57 (ec85815_3236_1_465 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec85815_3236_1_57 (ec85815_3236_1_465 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_3236_1_57 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_3236_1_87 (ec85815_3236_1_465 P)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_505 :
    Nat :=
  ec85815_3236_1_302 ec85815_3236_1_297

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_506 :
    Nat :=
  ec85815_3236_1_301 ec85815_3236_1_297

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_514 :
    Nat :=
  Nat.mul (nat_lit 65536) ec85815_3236_1_506

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_518 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_3236_1_120 (ec85815_3236_1_267 P) (ec85815_3236_1_313 P)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_520 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_3236_1_79 (ec85815_3236_1_267 P) (ec85815_3236_1_336 P)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_529 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_3236_1_520 P)

omit hf hc in
theorem ec85815_3236_1_533 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (nat_lit 0) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec85815_3236_1_274 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) (ec85815_3236_1_223 P))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec85815_3236_1_274 P) (ec85815_3236_1_223 P) Bool.false (nat_lit 1) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec85815_3236_1_62 (ec85815_3236_1_223 P) Bool.false (nat_lit 1) (nat_lit 1) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.one)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_538 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48883067041668) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48883067041668) ec85815_3236_1_44) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48883067041668) ec85815_3236_1_44 (ec85815_3236_1_231 P) (ec85815_3236_1_404 P)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_544 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec85815_3236_1_16) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_61 (ec85815_3236_1_375 P C f) (ec85815_3236_1_273 P C f)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_556 :
    Nat :=
  Nat.add ec85815_3236_1_326 ec85815_3236_1_355

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_558 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec85815_3236_1_19) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) ec85815_3236_1_19 (ec85815_3236_1_383 P C) (ec85815_3236_1_289 P C)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_559 :
    Nat :=
  Nat.add ec85815_3236_1_352 ec85815_3236_1_335

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_560 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_3236_1_295 P (ec85815_3236_1_396 P)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_566 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 48046073592)) ec85815_3236_1_556

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_568 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_85 (ec85815_3236_1_544 P C f)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_573 :
    Nat :=
  ec85815_3236_1_5 ec85815_3236_1_559

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_578 :
    Nat :=
  Nat.add ec85815_3236_1_343 ec85815_3236_1_371

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_586 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1447034684799)) ec85815_3236_1_578

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_589 :
    Nat :=
  Nat.add ec85815_3236_1_361 ec85815_3236_1_371

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_603 :
    Nat :=
  Nat.add ec85815_3236_1_359 ec85815_3236_1_394

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_606 :
    Nat :=
  ec85815_3236_1_5 ec85815_3236_1_603

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_611 :
    Nat :=
  Nat.add ec85815_3236_1_398 ec85815_3236_1_378

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_613 :
    Nat :=
  Nat.add ec85815_3236_1_353 ec85815_3236_1_417

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_620 :
    Nat :=
  ec85815_3236_1_11 ec85815_3236_1_611

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_621 :
    Nat :=
  ec85815_3236_1_5 ec85815_3236_1_613

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_624 :
    Nat :=
  Nat.add ec85815_3236_1_325 ec85815_3236_1_469

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_625 :
    Nat :=
  Nat.add ec85815_3236_1_380 ec85815_3236_1_416

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_629 :
    Nat :=
  Nat.add ec85815_3236_1_467 ec85815_3236_1_334

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_631 :
    Nat :=
  Nat.add ec85815_3236_1_357 ec85815_3236_1_455

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_632 :
    Nat :=
  Nat.add ec85815_3236_1_382 ec85815_3236_1_418

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_634 :
    Nat :=
  Nat.add ec85815_3236_1_405 ec85815_3236_1_403

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_635 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 241172457599)) ec85815_3236_1_625

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_638 :
    Nat :=
  ec85815_3236_1_5 ec85815_3236_1_624

omit hf hc in
theorem ec85815_3236_1_639 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec85815_3236_1_51 ec85815_3236_1_292 ec85815_3236_1_4 ec85815_3236_1_129 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4000004) ec85815_3236_1_51 ec85815_3236_1_292 ec85815_3236_1_4 ec85815_3236_1_232 ec85815_3236_1_129 ec85815_3236_1_315

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_644 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 5652479249)) ec85815_3236_1_631

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_646 :
    Nat :=
  ec85815_3236_1_11 ec85815_3236_1_634

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_651 :
    Nat :=
  Nat.add ec85815_3236_1_502 ec85815_3236_1_329

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_665 :
    Nat :=
  Nat.add ec85815_3236_1_395 ec85815_3236_1_458

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_667 :
    Nat :=
  ec85815_3236_1_5 ec85815_3236_1_665

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_670 :
    Nat :=
  Nat.add ec85815_3236_1_454 ec85815_3236_1_423

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_671 :
    Nat :=
  Nat.add ec85815_3236_1_433 ec85815_3236_1_447

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_672 :
    Nat :=
  ec85815_3236_1_11 ec85815_3236_1_670

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_676 :
    Nat :=
  ec85815_3236_1_17 ec85815_3236_1_671

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_687 :
    Nat :=
  Nat.add ec85815_3236_1_488 ec85815_3236_1_430

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_688 :
    Nat :=
  Nat.add ec85815_3236_1_420 ec85815_3236_1_505

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_693 :
    Nat :=
  ec85815_3236_1_17 ec85815_3236_1_687

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_694 :
    Nat :=
  Nat.add ec85815_3236_1_464 ec85815_3236_1_480

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_696 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1048575999)) ec85815_3236_1_688

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_698 :
    Nat :=
  Nat.add ec85815_3236_1_446 ec85815_3236_1_494

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_700 :
    Nat :=
  ec85815_3236_1_5 ec85815_3236_1_694

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_702 :
    Nat :=
  Nat.add ec85815_3236_1_319 ec85815_3236_1_589

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_703 :
    Nat :=
  ec85815_3236_1_17 ec85815_3236_1_698

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_705 :
    Nat :=
  ec85815_3236_1_5 ec85815_3236_1_702

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_707 :
    Nat :=
  Nat.add ec85815_3236_1_475 ec85815_3236_1_500

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_712 :
    Nat :=
  ec85815_3236_1_5 ec85815_3236_1_707

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_734 :
    Nat :=
  Nat.add ec85815_3236_1_629 ec85815_3236_1_388

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_736 :
    Nat :=
  ec85815_3236_1_5 ec85815_3236_1_734

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_738 :
    Nat :=
  Nat.add ec85815_3236_1_632 ec85815_3236_1_407

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_742 :
    Nat :=
  ec85815_3236_1_11 ec85815_3236_1_738

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_761 :
    Nat :=
  Nat.add ec85815_3236_1_700 ec85815_3236_1_340

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_771 :
    Nat :=
  Nat.add ec85815_3236_1_514 ec85815_3236_1_651

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_776 :
    Nat :=
  ec85815_3236_1_17 ec85815_3236_1_771

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_792 :
    Nat :=
  Nat.add ec85815_3236_1_621 ec85815_3236_1_606

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_811 :
    Nat :=
  Nat.add ec85815_3236_1_667 ec85815_3236_1_646

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_814 :
    Nat :=
  Nat.add ec85815_3236_1_672 ec85815_3236_1_644

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_818 :
    Nat :=
  Nat.add ec85815_3236_1_638 ec85815_3236_1_696

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_832 :
    Nat :=
  Nat.add ec85815_3236_1_676 ec85815_3236_1_712

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_849 :
    Nat :=
  Nat.add ec85815_3236_1_573 ec85815_3236_1_792

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_851 :
    Nat :=
  Nat.add ec85815_3236_1_705 ec85815_3236_1_736

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_858 :
    Nat :=
  Nat.add ec85815_3236_1_693 ec85815_3236_1_776

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_860 :
    Nat :=
  Nat.add ec85815_3236_1_586 ec85815_3236_1_811

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_868 :
    Nat :=
  Nat.add ec85815_3236_1_566 ec85815_3236_1_832

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_872 :
    Nat :=
  Nat.add ec85815_3236_1_703 ec85815_3236_1_818

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_878 :
    Nat :=
  Nat.add ec85815_3236_1_742 ec85815_3236_1_814

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_879 :
    Nat :=
  Nat.add ec85815_3236_1_635 ec85815_3236_1_851

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_887 :
    Nat :=
  Nat.add ec85815_3236_1_620 ec85815_3236_1_858

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_898 :
    Nat :=
  Nat.add ec85815_3236_1_761 ec85815_3236_1_868

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_915 :
    Nat :=
  Nat.add ec85815_3236_1_872 ec85815_3236_1_849

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_920 :
    Nat :=
  Nat.add ec85815_3236_1_860 ec85815_3236_1_878

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_929 :
    Nat :=
  Nat.add ec85815_3236_1_887 ec85815_3236_1_879

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_SmallMasks
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instLattice _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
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

@[reducible] noncomputable def ec98142_1129_1_529 :
    Nat :=
  Nat.add ec98142_1129_1_478 ec98142_1129_1_420

@[reducible] noncomputable def ec98142_1129_1_542 :
    Nat :=
  Nat.add ec98142_1129_1_381 ec98142_1129_1_522

@[reducible] noncomputable def ec98142_1129_1_562 :
    Nat :=
  Nat.add ec98142_1129_1_520 ec98142_1129_1_529

theorem ec98142_1129_1_693 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (z : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98142_1129_1_582 P i z) ec98142_1129_1_529 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98142_1129_1_582 P i z) (Nat.add ec98142_1129_1_520 ec98142_1129_1_529) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (z : Int) ↦ ec98142_1129_1_586 P i z ec98142_1129_1_520 ec98142_1129_1_529 Bool.false Bool.false (ec98142_1129_1_685 P i z)

theorem ec98142_1129_1_785 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @Ne.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P) → ∀ (z : Int), Not (@LE.le.{0} Real Real.instLE (ec98142_1129_1_337 P i z) (ec98142_1129_1_374 P)) → False :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (hi : @Ne.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P)) (z : Int) (h : Not (@LE.le.{0} Real Real.instLE (ec98142_1129_1_337 P i z) (ec98142_1129_1_374 P))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 20309953695738793873570529280) ec98142_1129_1_313 (ec98142_1129_1_600 P i) (Nat.add ec98142_1129_1_615 ec98142_1129_1_617) (ec98142_1129_1_766 P i hi (ec98142_1129_1_764 P i (ec98142_1129_1_756 P i hi (ec98142_1129_1_761 P i (ec98142_1129_1_612 P i ec98142_1129_1_500 Bool.false (nat_lit 19660799) (ec98142_1129_1_708 P i (ec98142_1129_1_36 (nat_lit 0) (ec98142_1129_1_368 P) (ec98142_1129_1_769 P i) (ec98142_1129_1_536 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 32) ec98142_1129_1_224 (ec98142_1129_1_580 P i z) (Nat.add ec98142_1129_1_542 ec98142_1129_1_562) (ec98142_1129_1_368 P) (ec98142_1129_1_769 P i) (ec98142_1129_1_229 ec98142_1129_1_3) (ec98142_1129_1_228 ec98142_1129_1_211) (ec98142_1129_1_783 P i z ec98142_1129_1_3 (ec98142_1129_1_368 P) (ec98142_1129_1_411 P) (ec98142_1129_1_628 P i z)) (ec98142_1129_1_775 P i z ec98142_1129_1_211 (ec98142_1129_1_769 P i) (ec98142_1129_1_772 P i z) (ec98142_1129_1_776 P i z)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.true (ec98142_1129_1_781 P i z ec98142_1129_1_542 ec98142_1129_1_562 Bool.true Bool.false (ec98142_1129_1_781 P i z ec98142_1129_1_381 ec98142_1129_1_522 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec98142_1129_1_779 P i z) (ec98142_1129_1_386 P) (ec98142_1129_1_773 P i z) ec98142_1129_1_232 ec98142_1129_1_262 (ec98142_1129_1_775 P i z (nat_lit 1) (ec98142_1129_1_386 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 32)) (ec98142_1129_1_630 P i z)) (ec98142_1129_1_783 P i z ec98142_1129_1_48 (ec98142_1129_1_773 P i z) (ec98142_1129_1_512 P) (ec98142_1129_1_627 P i z)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.false (ec98142_1129_1_374 P) (ec98142_1129_1_780 P i z) (ec98142_1129_1_784 P i z h) (ec98142_1129_1_375 P))) (ec98142_1129_1_682 P i z)) (ec98142_1129_1_693 P i z (ec98142_1129_1_781 P i z ec98142_1129_1_478 ec98142_1129_1_420 Bool.false Bool.false (ec98142_1129_1_588 P i z (ec98142_1129_1_768 P i) (ec98142_1129_1_769 P i) ec98142_1129_1_314 ec98142_1129_1_329 (ec98142_1129_1_775 P i z ec98142_1129_1_188 (ec98142_1129_1_768 P i) (ec98142_1129_1_568 P i z) (ec98142_1129_1_618 P i z)) (ec98142_1129_1_783 P i z ec98142_1129_1_211 (ec98142_1129_1_769 P i) (ec98142_1129_1_772 P i z) (ec98142_1129_1_776 P i z)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.pow_rules Bool.false (ec98142_1129_1_58 P i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)).2.2.1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec98142_1129_1_779 P i z) (ec98142_1129_1_782 P i z) (ec98142_1129_1_770 P i) ec98142_1129_1_277 ec98142_1129_1_280 (ec98142_1129_1_775 P i z ec98142_1129_1_76 (ec98142_1129_1_782 P i z) (ec98142_1129_1_538 P i z) (ec98142_1129_1_625 P i z)) (ec98142_1129_1_783 P i z ec98142_1129_1_125 (ec98142_1129_1_770 P i) (ec98142_1129_1_555 P i z) (ec98142_1129_1_624 P i z)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec98142_1129_1_771 P i z) (ec98142_1129_1_264 P i) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.intLe (ec98142_1129_1_778 P i z) (ec98142_1129_1_767 P i) (@LE.le.trans.{0} Int (inferInstance : Preorder Int) (ec98142_1129_1_778 P i z) (ec98142_1129_1_777 P i z) (ec98142_1129_1_767 P i) (@Eq.le.{0} Int (inferInstance : Preorder Int) (ec98142_1129_1_778 P i z) (ec98142_1129_1_777 P i z) (@abs_of_nonneg.{0} Int instLatticeInt Int.instAddGroup (ec98142_1129_1_777 P i z) Int.instAddLeftMono (@Int.emod_nonneg z (ec98142_1129_1_767 P i) (@LT.lt.ne'.{0} Int (inferInstance : Preorder Int) (ec98142_1129_1_767 P i) ec98142_1129_1_37 (ec98142_1129_1_774 P i hi))))) (@LT.lt.le.{0} Int (inferInstance : Preorder Int) (ec98142_1129_1_777 P i z) (ec98142_1129_1_767 P i) (@Int.emod_lt_of_pos z (ec98142_1129_1_767 P i) (ec98142_1129_1_774 P i hi))))) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec98142_1129_1_780 P i z) (ec98142_1129_1_771 P i z) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec98142_1129_1_374 P) (ec98142_1129_1_780 P i z) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec98142_1129_1_374 P) (ec98142_1129_1_375 P)) (ec98142_1129_1_784 P i z h)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec98142_1129_1_771 P i z) (ec98142_1129_1_780 P i z) (ec98142_1129_1_294 P i z)))))))))))))))) (@Eq.refl.{1} Bool Bool.true)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma small_mod {i : Label P} (hi : i ≠ P.star) (z : ℤ) :
    |((z % (P.prime i ^ P.s : ℕ) : ℤ) : ℝ)| ≤ exp (span P 385) := by
  exact (@Classical.byContradiction (@LE.le Real Real.instLE (ec98142_1129_1_337 P i z) (ec98142_1129_1_374 P)) (ec98142_1129_1_785 P i hi z))

lemma tiny_reduce {i : Label P} (hi : i ≠ P.star) (x : Mask P) :
    _root_.OAI.NumberTheory.ABC.Effective.Fold.Tiny (span P 385) (reduce (P.prime i) x) := by
  apply Tiny.of_entry (span_pos P _).le
  intro r
  rw [reduce, entry_ofEntry]
  exact small_mod P hi _

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_PaddedPath
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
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
@[reducible] noncomputable def ec27420_2864_1_82 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec27420_2864_1_47

omit hy in
@[reducible] noncomputable def ec27420_2864_1_88 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 128) ec27420_2864_1_43

omit hy in
@[reducible] noncomputable def ec27420_2864_1_89 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29514790517935282666600) ec27420_2864_1_45

omit hy in
@[reducible] noncomputable def ec27420_2864_1_91 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13944233973689191777979191001088) ec27420_2864_1_46

omit hy in
@[reducible] noncomputable def ec27420_2864_1_122 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10725960) ec27420_2864_1_73

omit hy in
@[reducible] noncomputable def ec27420_2864_1_123 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18446744073709551695800) ec27420_2864_1_72

omit hy in
@[reducible] noncomputable def ec27420_2864_1_127 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13944233973689191777979191001088) ec27420_2864_1_91

omit hy in
@[reducible] noncomputable def ec27420_2864_1_129 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 128) ec27420_2864_1_88

omit hy in
@[reducible] noncomputable def ec27420_2864_1_131 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) (nat_lit 1) ec27420_2864_1_36 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 55670000))

omit hy in
@[reducible] noncomputable def ec27420_2864_1_136 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec27420_2864_1_76 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec27420_2864_1_76

omit hy in
@[reducible] noncomputable def ec27420_2864_1_141 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29514790517935282666600) ec27420_2864_1_89

omit hy in
@[reducible] noncomputable def ec27420_2864_1_143 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 850232) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 850232) (nat_lit 1) ec27420_2864_1_36 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 850232))

omit hy in
@[reducible] noncomputable def ec27420_2864_1_146 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 128) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 128) (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 128) (nat_lit 1) (ec27420_2864_1_60 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 128))

omit hy in
@[reducible] noncomputable def ec27420_2864_1_147 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P ec27420_2864_1_106

omit hy in
@[reducible] noncomputable def ec27420_2864_1_148 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Int) → @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (y : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Int) ↦ ec27420_2864_1_85 P (ec27420_2864_1_26 P y)

omit hy in
@[reducible] noncomputable def ec27420_2864_1_151 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Int) → Int → Int :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (y : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Int) ↦ @HSub.hSub.{0, 0, 0} Int Int Int (@instHSub.{0} Int Int.instSub) (ec27420_2864_1_26 P y)

omit hy in
@[reducible] noncomputable def ec27420_2864_1_155 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13944233973689191777979191001088) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13944233973689191777979191001088) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13944233973689191777979191001088) (nat_lit 1) ec27420_2864_1_62 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 13944233973689191777979191001088))

omit hy in
@[reducible] noncomputable def ec27420_2864_1_157 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10725960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10725960) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10725960) (nat_lit 1) ec27420_2864_1_62 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 10725960))

omit hy in
@[reducible] noncomputable def ec27420_2864_1_161 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18446744073709551695800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18446744073709551695800) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18446744073709551695800) (nat_lit 1) ec27420_2864_1_62 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 18446744073709551695800))

omit hy in
@[reducible] noncomputable def ec27420_2864_1_162 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) (nat_lit 1) ec27420_2864_1_62 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680))

omit hy in
@[reducible] noncomputable def ec27420_2864_1_163 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29514790517935282666600) ec27420_2864_1_141

omit hy in
@[reducible] noncomputable def ec27420_2864_1_167 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) (nat_lit 1) ec27420_2864_1_62 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076))

omit hy in
@[reducible] noncomputable def ec27420_2864_1_168 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13944233973689191777979191001088) ec27420_2864_1_127

omit hy in
@[reducible] noncomputable def ec27420_2864_1_172 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18446744073709551695800) ec27420_2864_1_123

omit hy in
@[reducible] noncomputable def ec27420_2864_1_175 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4531024) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4531024) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4531024) (nat_lit 1) ec27420_2864_1_62 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4531024))

omit hy in
@[reducible] noncomputable def ec27420_2864_1_178 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 128) ec27420_2864_1_129

omit hy in
@[reducible] noncomputable def ec27420_2864_1_179 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) (nat_lit 1) ec27420_2864_1_62 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124))

omit hy in
@[reducible] noncomputable def ec27420_2864_1_180 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) ec27420_2864_1_62 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004))

omit hy in
@[reducible] noncomputable def ec27420_2864_1_185 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) (nat_lit 1) ec27420_2864_1_62 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944))

omit hy in
@[reducible] noncomputable def ec27420_2864_1_190 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_87 (ec27420_2864_1_60 P)

omit hy in
@[reducible] noncomputable def ec27420_2864_1_196 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13944233973689191777979191001088) ec27420_2864_1_168

omit hy in
@[reducible] noncomputable def ec27420_2864_1_202 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18446744073709551695800) ec27420_2864_1_172

omit hy in
@[reducible] noncomputable def ec27420_2864_1_204 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 128) ec27420_2864_1_178

omit hy in
@[reducible] noncomputable def ec27420_2864_1_209 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29514790517935282666600) ec27420_2864_1_163

omit hy in
@[reducible] noncomputable def ec27420_2864_1_219 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) ec27420_2864_1_58

omit hy in
@[reducible] noncomputable def ec27420_2864_1_223 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18446744073709551695800) ec27420_2864_1_202

omit hy in
@[reducible] noncomputable def ec27420_2864_1_231 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13944233973689191777979191001088) ec27420_2864_1_196

omit hy in
@[reducible] noncomputable def ec27420_2864_1_235 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29514790517935282666600) ec27420_2864_1_209

omit hy in
@[reducible] noncomputable def ec27420_2864_1_243 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13944233973689191777979191001088) ec27420_2864_1_231

omit hy in
@[reducible] noncomputable def ec27420_2864_1_245 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18446744073709551695800) ec27420_2864_1_223

omit hy in
@[reducible] noncomputable def ec27420_2864_1_247 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29514790517935282666600) ec27420_2864_1_235

omit hy in
@[reducible] noncomputable def ec27420_2864_1_248 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → Mul.{0} (@OAI.LinearAlgebra.Unitriangular.{0} (ec27420_2864_1_219 P) Int Int.instCommRing) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.LinearAlgebra.Unitriangular.instMul.{0} Int Int.instCommRing (ec27420_2864_1_219 P)

omit hy in
@[reducible] noncomputable def ec27420_2864_1_258 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18446744073709551695800) ec27420_2864_1_245

omit hy in
@[reducible] noncomputable def ec27420_2864_1_260 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13944233973689191777979191001088) ec27420_2864_1_243

omit hy in
@[reducible] noncomputable def ec27420_2864_1_264 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29514790517935282666600) ec27420_2864_1_247

omit hy in
@[reducible] noncomputable def ec27420_2864_1_267 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 850232) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) ec27420_2864_1_13) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 850232) ec27420_2864_1_13 ec27420_2864_1_62 ec27420_2864_1_143

omit hy in
@[reducible] noncomputable def ec27420_2864_1_268 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_86 ec27420_2864_1_174 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)

omit hy in
@[reducible] noncomputable def ec27420_2864_1_269 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec27420_2864_1_4 P) ec27420_2864_1_49

omit hy in
@[reducible] noncomputable def ec27420_2864_1_270 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec27420_2864_1_18) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) ec27420_2864_1_18 ec27420_2864_1_38 ec27420_2864_1_185

omit hy in
@[reducible] noncomputable def ec27420_2864_1_271 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) ec27420_2864_1_21) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) ec27420_2864_1_21 ec27420_2864_1_62 ec27420_2864_1_131

omit hy in
@[reducible] noncomputable def ec27420_2864_1_273 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P ec27420_2864_1_261

omit hy in
@[reducible] noncomputable def ec27420_2864_1_274 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P ec27420_2864_1_257

omit hy in
@[reducible] noncomputable def ec27420_2864_1_275 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29514790517935282666600) ec27420_2864_1_264

omit hy in
@[reducible] noncomputable def ec27420_2864_1_278 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ Real.exp (ec27420_2864_1_268 P)

omit hy in
@[reducible] noncomputable def ec27420_2864_1_281 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18446744073709551695800) ec27420_2864_1_258

omit hy in
@[reducible] noncomputable def ec27420_2864_1_282 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13944233973689191777979191001088) ec27420_2864_1_260

omit hy in
@[reducible] noncomputable def ec27420_2864_1_284 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27420_2864_1_269 P)

omit hy in
@[reducible] noncomputable def ec27420_2864_1_291 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) ec27420_2864_1_14) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_57 (ec27420_2864_1_93 P) ec27420_2864_1_179

omit hy in
@[reducible] noncomputable def ec27420_2864_1_292 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → HMul.{0, 0, 0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @instHMul.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (ec27420_2864_1_248 P)

omit hy in
@[reducible] noncomputable def ec27420_2864_1_293 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27420_2864_1_278 P)

omit hy in
@[reducible] noncomputable def ec27420_2864_1_296 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29514790517935282666600) ec27420_2864_1_275

omit hy in
@[reducible] noncomputable def ec27420_2864_1_297 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13944233973689191777979191001088) ec27420_2864_1_282

omit hy in
@[reducible] noncomputable def ec27420_2864_1_301 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18446744073709551695800) ec27420_2864_1_281

omit hy in
@[reducible] noncomputable def ec27420_2864_1_303 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10725960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10725960) ec27420_2864_1_7) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10725960) ec27420_2864_1_7 ec27420_2864_1_97 ec27420_2864_1_157

omit hy in
@[reducible] noncomputable def ec27420_2864_1_305 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) (ec27420_2864_1_284 P)

omit hy in
@[reducible] noncomputable def ec27420_2864_1_318 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13944233973689191777979191001088) ec27420_2864_1_297

omit hy in
@[reducible] noncomputable def ec27420_2864_1_332 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13944233973689191777979191001088) ec27420_2864_1_318

omit hy in
@[reducible] noncomputable def ec27420_2864_1_340 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_86 ec27420_2864_1_255 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)

omit hy in
@[reducible] noncomputable def ec27420_2864_1_342 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27420_2864_1_293 P) (ec27420_2864_1_37 P)

omit hy in
@[reducible] noncomputable def ec27420_2864_1_343 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27420_2864_1_332

omit hy in
@[reducible] noncomputable def ec27420_2864_1_344 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27420_2864_1_332

omit hy in
@[reducible] noncomputable def ec27420_2864_1_353 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ Real.exp (ec27420_2864_1_340 P)

omit hy in
@[reducible] noncomputable def ec27420_2864_1_358 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → MulOne.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @MulOneClass.toMulOne.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@Monoid.toMulOneClass.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@OAI.LinearAlgebra.Unitriangular.instMonoid.{0} Int Int.instCommRing (ec27420_2864_1_219 P)))

omit hy in
@[reducible] noncomputable def ec27420_2864_1_363 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_86 (ec27420_2864_1_278 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)

omit hy in
@[reducible] noncomputable def ec27420_2864_1_366 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_86 ec27420_2864_1_286 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)

omit hy in
@[reducible] noncomputable def ec27420_2864_1_375 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27420_2864_1_353 P)

omit hy in
@[reducible] noncomputable def ec27420_2864_1_376 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 850232) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) ec27420_2864_1_51) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 850232) ec27420_2864_1_51 ec27420_2864_1_38 ec27420_2864_1_267

omit hy in
@[reducible] noncomputable def ec27420_2864_1_377 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) ec27420_2864_1_53) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) ec27420_2864_1_53 ec27420_2864_1_33 ec27420_2864_1_271

omit hy in
@[reducible] noncomputable def ec27420_2864_1_381 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_86 ec27420_2864_1_287 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)

omit hy in
@[reducible] noncomputable def ec27420_2864_1_383 :
    Nat :=
  ec27420_2864_1_344 ec27420_2864_1_19

omit hy in
@[reducible] noncomputable def ec27420_2864_1_385 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27420_2864_1_363 P)

omit hy in
@[reducible] noncomputable def ec27420_2864_1_388 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ Real.exp (ec27420_2864_1_366 P)

omit hy in
@[reducible] noncomputable def ec27420_2864_1_392 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ Real.exp (ec27420_2864_1_381 P)

omit hy in
@[reducible] noncomputable def ec27420_2864_1_404 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27420_2864_1_392 P)

omit hy in
@[reducible] noncomputable def ec27420_2864_1_406 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27420_2864_1_388 P)

omit hy in
@[reducible] noncomputable def ec27420_2864_1_409 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) ec27420_2864_1_50) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_79 (ec27420_2864_1_59 P) (ec27420_2864_1_291 P)

omit hy in
@[reducible] noncomputable def ec27420_2864_1_420 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29514790517935282666600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29514790517935282666600) (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29514790517935282666600) (nat_lit 1) (ec27420_2864_1_366 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 29514790517935282666600))

omit hy in
@[reducible] noncomputable def ec27420_2864_1_421 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P → @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @ec27420_2864_1_64 P (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (ec27420_2864_1_292 P)

omit hy in
@[reducible] noncomputable def ec27420_2864_1_429 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec27420_2864_1_8) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) ec27420_2864_1_8 ec27420_2864_1_277 ec27420_2864_1_167

omit hy in
@[reducible] noncomputable def ec27420_2864_1_433 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec27420_2864_1_25) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) ec27420_2864_1_25 ec27420_2864_1_277 ec27420_2864_1_162

omit hy in
@[reducible] noncomputable def ec27420_2864_1_437 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4531024) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4531024) ec27420_2864_1_27) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4531024) ec27420_2864_1_27 (ec27420_2864_1_284 P) ec27420_2864_1_175

omit hy in
@[reducible] noncomputable def ec27420_2864_1_440 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27420_2864_1_406 P) (ec27420_2864_1_37 P)

omit hy in
@[reducible] noncomputable def ec27420_2864_1_442 :
    Nat :=
  ec27420_2864_1_344 ec27420_2864_1_168

omit hy in
@[reducible] noncomputable def ec27420_2864_1_444 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing → @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing → @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @ec27420_2864_1_64 P (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (ec27420_2864_1_292 P)

omit hy in
@[reducible] noncomputable def ec27420_2864_1_446 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 850232) ec27420_2864_1_83 ec27420_2864_1_376

omit hy in
@[reducible] noncomputable def ec27420_2864_1_453 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_86 (ec27420_2864_1_388 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)

omit hy in
@[reducible] noncomputable def ec27420_2864_1_454 :
    Nat :=
  Nat.mul (nat_lit 388) ec27420_2864_1_442

omit hy in
@[reducible] noncomputable def ec27420_2864_1_461 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) ec27420_2864_1_3) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) ec27420_2864_1_3 ec27420_2864_1_310 ec27420_2864_1_180

omit hy in
@[reducible] noncomputable def ec27420_2864_1_466 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_86 (ec27420_2864_1_392 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)

omit hy in
@[reducible] noncomputable def ec27420_2864_1_468 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27420_2864_1_466 P)

omit hy in
@[reducible] noncomputable def ec27420_2864_1_470 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec27420_2864_1_453 P)

omit hy in
@[reducible] noncomputable def ec27420_2864_1_475 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27420_2864_1_453 P)

omit hy in
@[reducible] noncomputable def ec27420_2864_1_476 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) ec27420_2864_1_14) :=
  ec27420_2864_1_57 ec27420_2864_1_324 ec27420_2864_1_179

omit hy in
@[reducible] noncomputable def ec27420_2864_1_479 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec27420_2864_1_466 P)

omit hy in
@[reducible] noncomputable def ec27420_2864_1_481 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec27420_2864_1_56 ec27420_2864_1_433

omit hy in
@[reducible] noncomputable def ec27420_2864_1_483 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27420_2864_1_475 P)

omit hy in
@[reducible] noncomputable def ec27420_2864_1_490 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_136 (ec27420_2864_1_409 P)

omit hy in
@[reducible] noncomputable def ec27420_2864_1_500 :
    Nat :=
  ec27420_2864_1_343 ec27420_2864_1_243

omit hy in
@[reducible] noncomputable def ec27420_2864_1_516 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec27420_2864_1_41 ec27420_2864_1_461

omit hy in
@[reducible] noncomputable def ec27420_2864_1_612 :
    Nat :=
  Nat.add ec27420_2864_1_454 ec27420_2864_1_383

omit hy in
@[reducible] noncomputable def ec27420_2864_1_615 :
    Nat :=
  ec27420_2864_1_5 ec27420_2864_1_612

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end


