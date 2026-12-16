-- Prove2me | Definitions.hex_43.hex_8a.Def_OAIQ844VE130
-- name    : OAIQ844VE130
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T17:35:21.29446+00:00
-- url     : https://prove2.me/theorems/438a0f8e-f554-5e2b-b5b3-8ea6c5b30c1e
-- title:
--   Definitions bundle OAIQ844VE130 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 218 declarations of OpenAI's Lean: 69 definitions and 149 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1803_1_240`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1803_1_257`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1803_1_447`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1803_1_458`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1803_1_470`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1803_1_510`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1803_1_563`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1803_1_633`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1803_1_658`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1803_1_684`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1803_1_693`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1803_1_773`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1803_1_798`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1803_1_963`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_177`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_232`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_248`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_254`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_292`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_302`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_368`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_385`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_392`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_412`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_466`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_470`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_471`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_495`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_503`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_516`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_539`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_712`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_721`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_755`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_3062_1_121`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_3062_1_130`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_3062_1_139`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_3062_1_142`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_3062_1_172`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_3062_1_173` and 29 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_TargetDigits`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/TargetDigits.lean), [`EffectiveVojta_Jacobian_WittLengthThreshold`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/WittLengthThreshold.lean), [`EffectiveVojta_Obstruction_TransportParameters`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TransportParameters.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE112`, `OAIQ844VE113`, `OAIQ844VE114`, `OAIQ844VE115`, `OAIQ844VE116` and `OAIQ844VE118` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE148`, `OAIQ844VE149`, `OAIQ844VE150`, `OAIQ844VE151`, `OAIQ844VE152`, `OAIQ844VE157` and `OAIQ844VE158`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Pointwise.Set.ListOfFn
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Ring.TransferInstance
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Exp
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
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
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
import Mathlib.NumberTheory.Harmonic.Bounds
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
import Mathlib.RingTheory.Finiteness.Subalgebra
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_32.hex_5f.Def_OAIQ844VE112
import Definitions.hex_23.hex_fb.Def_OAIQ844VE113
import Definitions.hex_bb.hex_51.Def_OAIQ844VE114
import Definitions.hex_db.hex_d7.Def_OAIQ844VE115
import Definitions.hex_32.hex_6f.Def_OAIQ844VE116
import Definitions.hex_03.hex_27.Def_OAIQ844VE118

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_TargetDigits
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Signed digits for the target

The digit base `θ` is itself a coordinate. We record degree bounds both
including and excluding this coordinate. Adjusting the units digit gives
exact equality on lifts.

The signed representation adapts `OAI.NumberTheory.ABC.Rational.ProbesDigits`
and uses the decoding and degree estimates of the bounded-degree Jacobian argument.
-/

noncomputable section
namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing

open OAI.NumberTheory.ABC.Witt MvPolynomial OAI.NumberTheory.ABC.Rational.Probes
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm
open Real (exp log)

namespace Augmented

variable {B K H : ℝ} (a : Augmented B K H)

/-! ## Bounds -/

variable (g : Scale B K H)
include g

omit g in
@[reducible] noncomputable def ec48127_5092_1_242 :
    Nat :=
  Nat.mul (nat_lit 20493) ec48127_5092_1_177

omit g in
@[reducible] noncomputable def ec48127_5092_1_252 :
    Nat :=
  Nat.mul (nat_lit 69) ec48127_5092_1_176

omit g in
@[reducible] noncomputable def ec48127_5092_1_254 :
    Nat :=
  ec48127_5092_1_137 ec48127_5092_1_18

omit g in
@[reducible] noncomputable def ec48127_5092_1_260 :
    Nat :=
  ec48127_5092_1_159 ec48127_5092_1_22

omit g in
@[reducible] noncomputable def ec48127_5092_1_266 :
    Nat :=
  ec48127_5092_1_147 ec48127_5092_1_24

/-! ## Target -/

/-! ## Lift -/

end Augmented

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_WittLengthThreshold
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# An explicit length threshold for the positive-slot argument

We make the parameter choices in the slot-counting argument explicit.
For complexity B (generator and path count/length, move cost,
dimension), choose K ≥ exp(B⁸) and aim at error 1/K.
A length parameter m ≥ exp(K²⁰) suffices.

A logarithmic lower bound on the harmonic sum gives concentration
even after weighting deviations exponentially.
-/

namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Charts

open OAI.NumberTheory.Vojta.Geometry.Jacobian.Count Real

variable {I : Type} [Fintype I] {m p L : ℕ} {B H K : ℝ}

omit [Fintype I] in
theorem ec76064_1669_1_938 :
    ∀ (B : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_651 B) (Nat.add ec76064_1669_1_498 ec76064_1669_1_496) (Bool.or Bool.true Bool.true) :=
  fun (B : Real) (hB : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) B) ↦ ec76064_1669_1_654 B ec76064_1669_1_498 ec76064_1669_1_496 Bool.true Bool.true (ec76064_1669_1_654 B ec76064_1669_1_273 ec76064_1669_1_390 Bool.false Bool.true (ec76064_1669_1_660 B ec76064_1669_1_252 Bool.false (nat_lit 639) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec76064_1669_1_651 B) ec76064_1669_1_108 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec76064_1669_1_209 (nat_lit 0) (ec76064_1669_1_652 B ec76064_1669_1_6 ec76064_1669_1_108 ec76064_1669_1_173 (ec76064_1669_1_782 B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec76064_1669_1_651 B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec76064_1669_1_108 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false)))) (ec76064_1669_1_660 B ec76064_1669_1_369 Bool.true (nat_lit 1663) (ec76064_1669_1_658 B ec76064_1669_1_311 ec76064_1669_1_111 ec76064_1669_1_260 ec76064_1669_1_223 (ec76064_1669_1_655 B ec76064_1669_1_296 ec76064_1669_1_253 (nat_lit 10) (ec76064_1669_1_652 B ec76064_1669_1_31 ec76064_1669_1_296 ec76064_1669_1_319 (ec76064_1669_1_753 B))) (ec76064_1669_1_657 B ec76064_1669_1_52 ec76064_1669_1_180 (nat_lit 7) (ec76064_1669_1_793 B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 680) ec76064_1669_1_44 ec76064_1669_1_407 (Nat.add ec76064_1669_1_184 ec76064_1669_1_134) ec76064_1669_1_311 ec76064_1669_1_111 (Nat.mul (nat_lit 10) ec76064_1669_1_149) (Nat.mul (nat_lit 7) ec76064_1669_1_72) (ec76064_1669_1_455 ec76064_1669_1_296 ec76064_1669_1_149 (nat_lit 10) (ec76064_1669_1_451 ec76064_1669_1_24 ec76064_1669_1_296 ec76064_1669_1_162 ec76064_1669_1_445)) (ec76064_1669_1_459 ec76064_1669_1_52 ec76064_1669_1_72 (nat_lit 7) (ec76064_1669_1_446 (nat_lit 1) ec76064_1669_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec76064_1669_1_684)) (nat_lit 9) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec76064_1669_1_453 ec76064_1669_1_313 ec76064_1669_1_104 ec76064_1669_1_184 ec76064_1669_1_134 (ec76064_1669_1_459 ec76064_1669_1_296 ec76064_1669_1_132 (nat_lit 100) (ec76064_1669_1_446 ec76064_1669_1_24 ec76064_1669_1_296 ec76064_1669_1_162 ec76064_1669_1_445)) (ec76064_1669_1_455 ec76064_1669_1_52 ec76064_1669_1_78 (nat_lit 70) (ec76064_1669_1_451 (nat_lit 1) ec76064_1669_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec76064_1669_1_684)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2))))) (ec76064_1669_1_913 B hB)

omit [Fintype I] in
theorem ec76064_1669_1_949 :
    ∀ (B : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) B → @LT.lt.{0} Real Real.instLT ec76064_1669_1_376 (ec76064_1669_1_289 B) :=
  fun (B : Real) (hB : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) B) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 118600) ec76064_1669_1_122 (ec76064_1669_1_634 B) (Nat.add ec76064_1669_1_498 ec76064_1669_1_496) ec76064_1669_1_376 (ec76064_1669_1_289 B) (Nat.add ec76064_1669_1_229 ec76064_1669_1_267) (ec76064_1669_1_154 ec76064_1669_1_67) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec76064_1669_1_651 B) ec76064_1669_1_108 ec76064_1669_1_316 ec76064_1669_1_229 ec76064_1669_1_267 (ec76064_1669_1_649 B ec76064_1669_1_6 ec76064_1669_1_108 ec76064_1669_1_173 (ec76064_1669_1_782 B)) (ec76064_1669_1_657 B ec76064_1669_1_296 ec76064_1669_1_255 (nat_lit 26) (ec76064_1669_1_649 B ec76064_1669_1_31 ec76064_1669_1_296 ec76064_1669_1_319 (ec76064_1669_1_753 B)))) (ec76064_1669_1_652 B ec76064_1669_1_67 (ec76064_1669_1_289 B) ec76064_1669_1_491 (ec76064_1669_1_653 B)) (nat_lit 639) (@Eq.refl.{1} Bool Bool.true) (ec76064_1669_1_938 B hB)

omit [Fintype I] in
theorem ec76064_1669_1_957 :
    ∀ (B : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) B → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec76064_1669_1_271 B) ec76064_1669_1_102 → False :=
  fun (B : Real) (hB : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) B) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec76064_1669_1_271 B) ec76064_1669_1_102) (ec76064_1669_1_289 B) ec76064_1669_1_376 (ec76064_1669_1_38 (nat_lit 26) (ec76064_1669_1_271 B) ec76064_1669_1_52 (ec76064_1669_1_824 B hB)) (ec76064_1669_1_949 B hB)

omit [Fintype I] in
theorem ec76064_1669_1_958 :
    ∀ (B : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) B → @LT.lt.{0} Real Real.instLT ec76064_1669_1_102 (ec76064_1669_1_271 B) :=
  fun (B : Real) (hB : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) B) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec76064_1669_1_271 B) ec76064_1669_1_102 (ec76064_1669_1_957 B hB)

omit [Fintype I] in
theorem ec76064_1669_1_1035 :
    ∀ (L : Nat) (B : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_810 L B) (Nat.add ec76064_1669_1_440 ec76064_1669_1_521) Bool.true :=
  fun (L : Nat) (B : Real) (hB : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) B) ↦ ec76064_1669_1_1013 L B (ec76064_1669_1_958 B hB)

omit [Fintype I] in
theorem ec76064_1669_1_1036 :
    ∀ (L : Nat) (B : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_810 L B) (Nat.mul (Nat.succ (nat_lit 6553524)) ec76064_1669_1_666) Bool.true :=
  fun (L : Nat) (B : Real) (hB : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) B) ↦ ec76064_1669_1_813 L B ec76064_1669_1_666 Bool.true (nat_lit 6553524) (ec76064_1669_1_1035 L B hB)

omit [Fintype I] in
theorem ec76064_1669_1_1037 :
    ∀ (L : Nat) (B : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_810 L B) ec76064_1669_1_731 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_810 L B) (Nat.add ec76064_1669_1_667 ec76064_1669_1_731) (Bool.or Bool.true Bool.false) :=
  fun (L : Nat) (B : Real) (hB : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) B) ↦ ec76064_1669_1_812 L B ec76064_1669_1_667 ec76064_1669_1_731 Bool.true Bool.false (ec76064_1669_1_1036 L B hB)

omit [Fintype I] in
theorem ec76064_1669_1_1059 :
    ∀ (L : Nat) (B : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) B → @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast L) B → Not (@LE.le.{0} Real Real.instLE (ec76064_1669_1_629 L) (ec76064_1669_1_286 B)) → False :=
  fun (L : Nat) (B : Real) (hB : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) B) (hL : @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast L) B) (h : Not (@LE.le.{0} Real Real.instLE (ec76064_1669_1_629 L) (ec76064_1669_1_286 B))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 15528748) ec76064_1669_1_324 (ec76064_1669_1_762 L B) (Nat.add ec76064_1669_1_785 ec76064_1669_1_798) (ec76064_1669_1_1051 L B ec76064_1669_1_785 ec76064_1669_1_798 Bool.true Bool.true (ec76064_1669_1_1051 L B ec76064_1669_1_726 ec76064_1669_1_740 Bool.true Bool.false (ec76064_1669_1_1051 L B ec76064_1669_1_639 ec76064_1669_1_669 Bool.false Bool.true (ec76064_1669_1_1048 L B ec76064_1669_1_633 Bool.false (nat_lit 63999) (ec76064_1669_1_775 L B (ec76064_1669_1_58 L) (ec76064_1669_1_15 B) ec76064_1669_1_405 ec76064_1669_1_436 (ec76064_1669_1_1052 L B ec76064_1669_1_183 (ec76064_1669_1_58 L) ec76064_1669_1_659 (ec76064_1669_1_833 L B)) (ec76064_1669_1_830 L B) (ec76064_1669_1_1057 L B hL h))) (ec76064_1669_1_919 L B)) (ec76064_1669_1_967 L B)) (ec76064_1669_1_994 L B hB (ec76064_1669_1_1051 L B ec76064_1669_1_744 ec76064_1669_1_745 Bool.false Bool.true (ec76064_1669_1_1051 L B ec76064_1669_1_675 ec76064_1669_1_697 Bool.false Bool.false (ec76064_1669_1_1048 L B ec76064_1669_1_672 Bool.false (nat_lit 12799) (ec76064_1669_1_888 L B (ec76064_1669_1_1058 L B h))) (ec76064_1669_1_1048 L B ec76064_1669_1_695 Bool.false (nat_lit 51199) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec76064_1669_1_767 L B) (ec76064_1669_1_364 L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec76064_1669_1_288 L) (ec76064_1669_1_58 L)) ec76064_1669_1_460 ec76064_1669_1_642 (ec76064_1669_1_1052 L B ec76064_1669_1_274 (ec76064_1669_1_364 L) (ec76064_1669_1_732 L B) (ec76064_1669_1_826 L B)) (ec76064_1669_1_771 L B (ec76064_1669_1_288 L) (ec76064_1669_1_58 L) ec76064_1669_1_474 ec76064_1669_1_413 (ec76064_1669_1_768 L B ec76064_1669_1_294 (ec76064_1669_1_288 L) (ec76064_1669_1_749 L B) (ec76064_1669_1_805 L B)) (ec76064_1669_1_835 L B)) ((ec76064_1669_1_318 L).2.2.2.2.2.2.2.2.2.2.1 ((ec76064_1669_1_318 L).1 (ec76064_1669_1_143 (ec76064_1669_1_580 L) (Nat.add ec76064_1669_1_165 ec76064_1669_1_486) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec76064_1669_1_272 L) (nat_lit 0) ec76064_1669_1_208 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec76064_1669_1_608 L)) (ec76064_1669_1_612 L ec76064_1669_1_43 (ec76064_1669_1_272 L) ec76064_1669_1_419 (ec76064_1669_1_609 L)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec76064_1669_1_618 L ec76064_1669_1_165 ec76064_1669_1_486 Bool.false Bool.true (ec76064_1669_1_615 L OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec76064_1669_1_108 (nat_lit 0) ec76064_1669_1_125 (ec76064_1669_1_619 L) (ec76064_1669_1_614 L (nat_lit 1) ec76064_1669_1_108 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec76064_1669_1_761 L)) ec76064_1669_1_198) (ec76064_1669_1_618 L ec76064_1669_1_237 ec76064_1669_1_408 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec76064_1669_1_608 L) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec76064_1669_1_296 (nat_lit 0) ec76064_1669_1_170 (ec76064_1669_1_619 L) (ec76064_1669_1_614 L ec76064_1669_1_20 ec76064_1669_1_296 ec76064_1669_1_210 (ec76064_1669_1_733 L)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 676) ec76064_1669_1_33 ec76064_1669_1_409 (Nat.add ec76064_1669_1_197 ec76064_1669_1_292) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec76064_1669_1_296 (nat_lit 0) (ec76064_1669_1_56 ec76064_1669_1_4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec76064_1669_1_454) (ec76064_1669_1_447 ec76064_1669_1_4 ec76064_1669_1_296 ec76064_1669_1_171 ec76064_1669_1_450) (nat_lit 99) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec76064_1669_1_454 ec76064_1669_1_197 ec76064_1669_1_292 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec76064_1669_1_454 ec76064_1669_1_146 Bool.false (nat_lit 68) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec76064_1669_1_454 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec76064_1669_1_52 (nat_lit 0) ec76064_1669_1_73 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec76064_1669_1_454) (ec76064_1669_1_449 (nat_lit 1) ec76064_1669_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 676)) ec76064_1669_1_685) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec76064_1669_1_52 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec76064_1669_1_454 ec76064_1669_1_95 ec76064_1669_1_313 ec76064_1669_1_120 ec76064_1669_1_161 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec76064_1669_1_454 ec76064_1669_1_52 ec76064_1669_1_84 (nat_lit 69) (ec76064_1669_1_447 (nat_lit 1) ec76064_1669_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 676)) ec76064_1669_1_685)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec76064_1669_1_454 ec76064_1669_1_296 ec76064_1669_1_130 (nat_lit 100) (ec76064_1669_1_449 ec76064_1669_1_4 ec76064_1669_1_296 ec76064_1669_1_171 ec76064_1669_1_450)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1)))) (ec76064_1669_1_615 L (ec76064_1669_1_147 ec76064_1669_1_312) (ec76064_1669_1_272 L) ec76064_1669_1_306 ec76064_1669_1_235 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec76064_1669_1_608 L) ec76064_1669_1_108 ec76064_1669_1_312 ec76064_1669_1_148 ec76064_1669_1_224 (ec76064_1669_1_612 L (nat_lit 1) ec76064_1669_1_108 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec76064_1669_1_761 L)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec76064_1669_1_608 L) ec76064_1669_1_296 ec76064_1669_1_163 (nat_lit 1) (ec76064_1669_1_612 L ec76064_1669_1_20 ec76064_1669_1_296 ec76064_1669_1_210 (ec76064_1669_1_733 L)))) (ec76064_1669_1_614 L ec76064_1669_1_43 (ec76064_1669_1_272 L) ec76064_1669_1_419 (ec76064_1669_1_609 L)) (ec76064_1669_1_27 (nat_lit 1) (nat_lit 0) ec76064_1669_1_52 (ec76064_1669_1_258 L) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 20) ec76064_1669_1_141 (ec76064_1669_1_571 L) (Nat.add ec76064_1669_1_339 ec76064_1669_1_624) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec76064_1669_1_52) (ec76064_1669_1_258 L) (Nat.mul (nat_lit 2) ec76064_1669_1_160) (ec76064_1669_1_153 ec76064_1669_1_19) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec76064_1669_1_605 L) ec76064_1669_1_52 ec76064_1669_1_160 (nat_lit 2) (ec76064_1669_1_596 L (nat_lit 1) ec76064_1669_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) (ec76064_1669_1_784 L))) (ec76064_1669_1_600 L ec76064_1669_1_19 (ec76064_1669_1_258 L) ec76064_1669_1_178 (ec76064_1669_1_760 L)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (ec76064_1669_1_606 L ec76064_1669_1_339 ec76064_1669_1_624 Bool.false Bool.false (ec76064_1669_1_628 L (ec76064_1669_1_28 L) ec76064_1669_1_157 ec76064_1669_1_243 (ec76064_1669_1_789 L) (ec76064_1669_1_596 L ec76064_1669_1_35 (ec76064_1669_1_28 L) (ec76064_1669_1_377 L) (ec76064_1669_1_729 L)) (ec76064_1669_1_1056 L B h)) (ec76064_1669_1_606 L ec76064_1669_1_352 ec76064_1669_1_470 Bool.false Bool.false (ec76064_1669_1_628 L ec76064_1669_1_109 ec76064_1669_1_157 ec76064_1669_1_264 (ec76064_1669_1_789 L) (ec76064_1669_1_596 L ec76064_1669_1_79 ec76064_1669_1_109 (ec76064_1669_1_441 L) (ec76064_1669_1_604 L)) ec76064_1669_1_421) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec76064_1669_1_605 L) (ec76064_1669_1_216 L) (ec76064_1669_1_258 L) ec76064_1669_1_385 ec76064_1669_1_232 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec76064_1669_1_605 L) (ec76064_1669_1_28 L) ec76064_1669_1_109 ec76064_1669_1_251 ec76064_1669_1_262 (ec76064_1669_1_600 L ec76064_1669_1_35 (ec76064_1669_1_28 L) (ec76064_1669_1_377 L) (ec76064_1669_1_729 L)) (ec76064_1669_1_600 L ec76064_1669_1_79 ec76064_1669_1_109 (ec76064_1669_1_441 L) (ec76064_1669_1_604 L))) (ec76064_1669_1_596 L ec76064_1669_1_19 (ec76064_1669_1_258 L) ec76064_1669_1_178 (ec76064_1669_1_760 L)) (ec76064_1669_1_69 L)))))))))) (ec76064_1669_1_1055 L B h)))))) (ec76064_1669_1_1051 L B ec76064_1669_1_688 ec76064_1669_1_689 Bool.true Bool.true (ec76064_1669_1_1048 L B ec76064_1669_1_681 Bool.true (nat_lit 51199) (ec76064_1669_1_870 L B (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLt Bool.false Bool.false Bool.false (nat_lit 0) (nat_lit 2) (ec76064_1669_1_271 B) (ec76064_1669_1_355 L) (ec76064_1669_1_824 B hB) (ec76064_1669_1_1009 L B (ec76064_1669_1_1047 L B (ec76064_1669_1_1049 L B ec76064_1669_1_794 ec76064_1669_1_800 Bool.true Bool.true (ec76064_1669_1_1042 L B (ec76064_1669_1_988 L B (ec76064_1669_1_1015 L B (ec76064_1669_1_1050 L B ec76064_1669_1_677 Bool.true (nat_lit 13107199) (ec76064_1669_1_997 L B (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.false (ec76064_1669_1_286 B) (ec76064_1669_1_629 L) (ec76064_1669_1_1053 L B h) (ec76064_1669_1_287 B))))))) (ec76064_1669_1_1049 L B ec76064_1669_1_779 ec76064_1669_1_787 Bool.true Bool.true (ec76064_1669_1_1034 L B (ec76064_1669_1_1050 L B ec76064_1669_1_727 Bool.false (nat_lit 13107199) (ec76064_1669_1_1005 L B ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec76064_1669_1_497 L) (ec76064_1669_1_299 L)).2.2.2.2.2.2.2.2.2.2.1 (ec76064_1669_1_1054 L B h))))) (ec76064_1669_1_1049 L B ec76064_1669_1_701 ec76064_1669_1_758 Bool.false Bool.true (ec76064_1669_1_1050 L B ec76064_1669_1_698 Bool.false (nat_lit 39321599) (ec76064_1669_1_945 L B (ec76064_1669_1_1057 L B hL h))) (ec76064_1669_1_1037 L B hB (ec76064_1669_1_1050 L B ec76064_1669_1_730 Bool.false (nat_lit 13107199) (ec76064_1669_1_995 L B (ec76064_1669_1_1058 L B h)))))))))))) (ec76064_1669_1_899 L B))))) (@Eq.refl.{1} Bool Bool.true)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma reserve_le (hB : 10 ≤ B) (hL : L ≤ B) :
    reserve L ≤ exp (B ^ 8) := by
  first
    | exact
        (@Classical.byContradiction (@LE.le Real Real.instLE (ec76064_1669_1_629 L) (ec76064_1669_1_286 B)) (ec76064_1669_1_1059 L B hB hL))
    | exact
        (NESTED_SKIPPED)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_240 :
    Nat :=
  Nat.mul (nat_lit 49990631424) ec76064_1803_1_118

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_257 :
    Nat :=
  Nat.mul (nat_lit 184467440737095516153) ec76064_1803_1_130

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_447 :
    Nat :=
  Nat.mul (nat_lit 7) ec76064_1803_1_324

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_458 :
    Nat :=
  ec76064_1803_1_291 ec76064_1803_1_11

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_470 :
    Nat :=
  ec76064_1803_1_291 ec76064_1803_1_77

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_510 :
    Nat :=
  ec76064_1803_1_291 ec76064_1803_1_111

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_563 :
    Nat :=
  Nat.add ec76064_1803_1_257 ec76064_1803_1_335

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_633 :
    Nat :=
  Nat.add ec76064_1803_1_443 ec76064_1803_1_458

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_658 :
    Nat :=
  ec76064_1803_1_8 ec76064_1803_1_633

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_684 :
    Nat :=
  Nat.add ec76064_1803_1_512 ec76064_1803_1_447

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_693 :
    Nat :=
  Nat.add ec76064_1803_1_510 ec76064_1803_1_470

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_773 :
    Nat :=
  Nat.add ec76064_1803_1_461 ec76064_1803_1_693

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_798 :
    Nat :=
  ec76064_1803_1_8 ec76064_1803_1_773

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_963 :
    Nat :=
  Nat.add ec76064_1803_1_658 ec76064_1803_1_798

omit [Fintype I] in
theorem ec76064_1803_1_1068 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_1019 I ec_h0) ec76064_1803_1_95 ec76064_1803_1_239 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_1019 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec76064_1803_1_95) (Nat.mul n ec76064_1803_1_239) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_1037 I ec_h0 ec76064_1803_1_95 ec76064_1803_1_239

omit [Fintype I] in
theorem ec76064_1803_1_1139 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (B y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_1128 I ec_h0 B) (ec76064_1803_1_161 I ec_h0) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_1128 I ec_h0 B) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_1128 I ec_h0 B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec76064_1803_1_161 I ec_h0) y) (Nat.add k l) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (B : Real) ↦ ec76064_1803_1_1133 I ec_h0 B (ec76064_1803_1_161 I ec_h0)

omit [Fintype I] in
theorem ec76064_1803_1_1190 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 399969615912) ec76064_1803_1_112 (ec76064_1803_1_1016 I ec_h0)) ec76064_1803_1_95 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_1803_1_112 (nat_lit 1)) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_1032 I ec_h0 (nat_lit 1) ec76064_1803_1_95 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 399969615912)) (ec76064_1803_1_1181 I ec_h0)

omit [Fintype I] in
theorem ec76064_1803_1_1201 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 737869762948382064760) ec76064_1803_1_267 (ec76064_1803_1_1070 I ec_h0)) ec76064_1803_1_95 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_1803_1_267 (nat_lit 1)) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_1080 I ec_h0 (nat_lit 1) ec76064_1803_1_95 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 737869762948382064760)) (ec76064_1803_1_1199 I ec_h0)

omit [Fintype I] in
theorem ec76064_1803_1_1211 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 38000292791841676369600) ec76064_1803_1_532 (ec76064_1803_1_1155 I ec_h0 B)) (ec76064_1803_1_525 B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_1803_1_532 ec76064_1803_1_485) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (B : Real) ↦ ec76064_1803_1_1164 I ec_h0 B ec76064_1803_1_485 (ec76064_1803_1_525 B) (ec76064_1803_1_1120 I ec_h0 B) (ec76064_1803_1_1200 I ec_h0 B)

omit [Fintype I] in
theorem ec76064_1803_1_1212 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 76604) ec76064_1803_1_521 (ec76064_1803_1_1119 I ec_h0 B)) (ec76064_1803_1_161 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_1803_1_521 ec76064_1803_1_211) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (B : Real) ↦ ec76064_1803_1_1126 I ec_h0 B ec76064_1803_1_211 (ec76064_1803_1_161 I ec_h0) (ec76064_1803_1_1012 I ec_h0) (ec76064_1803_1_1208 I ec_h0 B)

omit [Fintype I] in
theorem ec76064_1803_1_1252 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec76064_1803_1_1003 (Nat.add ec76064_1803_1_506 ec76064_1803_1_674) Bool.true :=
  ec76064_1803_1_1008 ec76064_1803_1_636 ec76064_1803_1_686 ec76064_1803_1_506 ec76064_1803_1_674 (ec76064_1803_1_1005 ec76064_1803_1_120 ec76064_1803_1_636 ec76064_1803_1_809 ec76064_1803_1_1001) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP ec76064_1803_1_1003 ec76064_1803_1_188 ec76064_1803_1_572 ec76064_1803_1_409 ec76064_1803_1_508 (ec76064_1803_1_1000 ec76064_1803_1_38 ec76064_1803_1_188 ec76064_1803_1_326 ec76064_1803_1_1180) (ec76064_1803_1_1009 ec76064_1803_1_562 ec76064_1803_1_482 (nat_lit 3) (ec76064_1803_1_1000 ec76064_1803_1_47 ec76064_1803_1_562 ec76064_1803_1_590 ec76064_1803_1_1151))) ec76064_1803_1_1248

omit [Fintype I] in
theorem ec76064_1803_1_1253 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec76064_1803_1_1003 (Nat.mul (Nat.succ (nat_lit 9)) ec76064_1803_1_789) Bool.true :=
  ec76064_1803_1_1007 ec76064_1803_1_789 Bool.true (nat_lit 9) ec76064_1803_1_1252

omit [Fintype I] in
theorem ec76064_1803_1_1260 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec76064_1803_1_1003 (Nat.add ec76064_1803_1_707 ec76064_1803_1_804) (Bool.or Bool.true Bool.true) :=
  ec76064_1803_1_1006 ec76064_1803_1_707 ec76064_1803_1_804 Bool.true Bool.true (ec76064_1803_1_1007 ec76064_1803_1_669 Bool.true (nat_lit 2) (ec76064_1803_1_1008 ec76064_1803_1_573 ec76064_1803_1_187 ec76064_1803_1_504 ec76064_1803_1_444 (ec76064_1803_1_1010 ec76064_1803_1_562 ec76064_1803_1_491 (nat_lit 10) (ec76064_1803_1_1005 ec76064_1803_1_47 ec76064_1803_1_562 ec76064_1803_1_590 ec76064_1803_1_1151)) (ec76064_1803_1_1009 ec76064_1803_1_95 ec76064_1803_1_316 (nat_lit 7) (ec76064_1803_1_1000 (nat_lit 1) ec76064_1803_1_95 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 284)) ec76064_1803_1_1188)) ec76064_1803_1_1203)) ec76064_1803_1_1253

omit [Fintype I] in
theorem ec76064_1803_1_1263 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec76064_1803_1_1003 (Nat.add ec76064_1803_1_527 ec76064_1803_1_985) (Bool.or Bool.false Bool.true) :=
  ec76064_1803_1_1006 ec76064_1803_1_527 ec76064_1803_1_985 Bool.false Bool.true (ec76064_1803_1_1007 ec76064_1803_1_486 Bool.false (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec76064_1803_1_1003 ec76064_1803_1_188 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec76064_1803_1_419 (nat_lit 0) (ec76064_1803_1_1005 ec76064_1803_1_38 ec76064_1803_1_188 ec76064_1803_1_326 ec76064_1803_1_1180) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec76064_1803_1_1003) ec76064_1803_1_387)) ec76064_1803_1_1260

omit [Fintype I] in
theorem ec76064_1803_1_1265 :
    @LT.lt.{0} Real Real.instLT ec76064_1803_1_663 ec76064_1803_1_162 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 284) ec76064_1803_1_221 ec76064_1803_1_987 (Nat.add ec76064_1803_1_527 ec76064_1803_1_985) ec76064_1803_1_663 ec76064_1803_1_162 (Nat.mul (nat_lit 10) ec76064_1803_1_513) (Nat.mul (nat_lit 21) ec76064_1803_1_374) (ec76064_1803_1_1009 ec76064_1803_1_636 ec76064_1803_1_513 (nat_lit 10) (ec76064_1803_1_1000 ec76064_1803_1_120 ec76064_1803_1_636 ec76064_1803_1_809 ec76064_1803_1_1001)) (ec76064_1803_1_1010 ec76064_1803_1_95 ec76064_1803_1_374 (nat_lit 21) (ec76064_1803_1_1005 (nat_lit 1) ec76064_1803_1_95 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 284)) ec76064_1803_1_1188)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) ec76064_1803_1_1263

omit [Fintype I] in
theorem ec76064_1803_1_1267 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1803_1_1053 I ec_h0) (Nat.add ec76064_1803_1_535 ec76064_1803_1_422) Bool.true :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_1061 I ec_h0 ec76064_1803_1_663 ec76064_1803_1_162 ec76064_1803_1_535 ec76064_1803_1_422 (ec76064_1803_1_1059 I ec_h0 ec76064_1803_1_636 ec76064_1803_1_501 (nat_lit 10) (ec76064_1803_1_1056 I ec_h0 ec76064_1803_1_143 ec76064_1803_1_636 (ec76064_1803_1_951 I ec_h0) (ec76064_1803_1_1054 I ec_h0))) (ec76064_1803_1_1072 I ec_h0 (nat_lit 21) (ec76064_1803_1_1197 I ec_h0)) ec76064_1803_1_1265

omit [Fintype I] in
theorem ec76064_1803_1_1268 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1803_1_1053 I ec_h0) (Nat.mul (Nat.succ (nat_lit 99)) ec76064_1803_1_695) Bool.true :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_1060 I ec_h0 ec76064_1803_1_695 Bool.true (nat_lit 99) (ec76064_1803_1_1267 I ec_h0)

omit [Fintype I] in
theorem ec76064_1803_1_1269 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1803_1_1053 I ec_h0) ec76064_1803_1_968 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1803_1_1053 I ec_h0) (Nat.add ec76064_1803_1_720 ec76064_1803_1_968) (Bool.or Bool.true Bool.true) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_1062 I ec_h0 ec76064_1803_1_720 ec76064_1803_1_968 Bool.true Bool.true (ec76064_1803_1_1268 I ec_h0)

omit [Fintype I] in
theorem ec76064_1803_1_1337 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 399969615912) ec76064_1803_1_112 (ec76064_1803_1_1016 I ec_h0)) ec76064_1803_1_95 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_1803_1_112 (nat_lit 1)) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_1190 I ec_h0

omit [Fintype I] in
theorem ec76064_1803_1_1357 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 737869762948382064692) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 737869762948382064692) ec76064_1803_1_119 (ec76064_1803_1_1014 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 737869762948382064692) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 737869762948382064692) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 737869762948382064692) ec76064_1803_1_119 (ec76064_1803_1_1014 I ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_1803_1_119 d) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_1020 I ec_h0

omit [Fintype I] in
theorem ec76064_1803_1_1362 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 399969615912) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 399969615912) ec76064_1803_1_112 (ec76064_1803_1_1016 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 399969615912) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 399969615912) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 399969615912) ec76064_1803_1_112 (ec76064_1803_1_1016 I ec_h0)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_1803_1_112 d) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_1032 I ec_h0

omit [Fintype I] in
theorem ec76064_1803_1_1369 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 737869762948382064692) ec76064_1803_1_119 (ec76064_1803_1_1014 I ec_h0) ec76064_1803_1_119 (ec76064_1803_1_1014 I ec_h0) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_1018 I ec_h0

omit [Fintype I] in
theorem ec76064_1803_1_1371 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 399969615912) ec76064_1803_1_112 (ec76064_1803_1_1016 I ec_h0) ec76064_1803_1_112 (ec76064_1803_1_1016 I ec_h0) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_1026 I ec_h0

omit [Fintype I] in
theorem ec76064_1803_1_1384 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 737869762948382064760) ec76064_1803_1_267 (ec76064_1803_1_1070 I ec_h0)) ec76064_1803_1_95 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_1803_1_267 (nat_lit 1)) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_1201 I ec_h0

omit [Fintype I] in
theorem ec76064_1803_1_1387 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_1019 I ec_h0) ec76064_1803_1_95 ec76064_1803_1_239 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_1019 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec76064_1803_1_95) (Nat.mul n ec76064_1803_1_239) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_1068 I ec_h0

omit [Fintype I] in
theorem ec76064_1803_1_1400 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (B : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1803_1_1165 I ec_h0 B) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1803_1_1165 I ec_h0 B) (Nat.mul (Nat.succ n) k) s :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (B : Real) ↦ ec76064_1803_1_1170 I ec_h0 B

omit [Fintype I] in
theorem ec76064_1803_1_1401 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 76604) ec76064_1803_1_521 (ec76064_1803_1_1119 I ec_h0 B) ec76064_1803_1_123 (ec76064_1803_1_947 I ec_h0) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (B : Real) ↦ ec76064_1803_1_1215 I ec_h0 B

omit [Fintype I] in
theorem ec76064_1803_1_1402 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 38000292791841676369600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 38000292791841676369600) ec76064_1803_1_532 (ec76064_1803_1_1155 I ec_h0 B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 38000292791841676369600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 38000292791841676369600) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 38000292791841676369600) ec76064_1803_1_532 (ec76064_1803_1_1155 I ec_h0 B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_1803_1_532 d) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (B : Real) ↦ ec76064_1803_1_1162 I ec_h0 B

omit [Fintype I] in
theorem ec76064_1803_1_1403 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 38000292791841676369600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 38000292791841676369600) ec76064_1803_1_532 (ec76064_1803_1_1155 I ec_h0 B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 38000292791841676369600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 38000292791841676369600) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 38000292791841676369600) ec76064_1803_1_532 (ec76064_1803_1_1155 I ec_h0 B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_1803_1_532 d) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (B : Real) ↦ ec76064_1803_1_1164 I ec_h0 B

omit [Fintype I] in
theorem ec76064_1803_1_1404 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_1165 I ec_h0 B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_1165 I ec_h0 B) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1803_1_1165 I ec_h0 B) (Nat.add k l) Bool.true :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (B : Real) ↦ ec76064_1803_1_1171 I ec_h0 B

omit [Fintype I] in
theorem ec76064_1803_1_1407 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (B : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1803_1_1128 I ec_h0 B) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1803_1_1128 I ec_h0 B) (Nat.mul (Nat.succ n) k) s :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (B : Real) ↦ ec76064_1803_1_1135 I ec_h0 B

omit [Fintype I] in
theorem ec76064_1803_1_1410 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (B y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_1128 I ec_h0 B) (ec76064_1803_1_161 I ec_h0) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_1128 I ec_h0 B) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_1128 I ec_h0 B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec76064_1803_1_161 I ec_h0) y) (Nat.add k l) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (B : Real) ↦ ec76064_1803_1_1139 I ec_h0 B

omit [Fintype I] in
theorem ec76064_1803_1_1412 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (B : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1803_1_1128 I ec_h0 B) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1803_1_1128 I ec_h0 B) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1803_1_1128 I ec_h0 B) (Nat.add k l) (Bool.or s t) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (B : Real) ↦ ec76064_1803_1_1130 I ec_h0 B

omit [Fintype I] in
theorem ec76064_1803_1_1413 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_1128 I ec_h0 B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_1128 I ec_h0 B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (B : Real) ↦ ec76064_1803_1_1131 I ec_h0 B

omit [Fintype I] in
theorem ec76064_1803_1_1415 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 76604) ec76064_1803_1_521 (ec76064_1803_1_1119 I ec_h0 B)) (ec76064_1803_1_161 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_1803_1_521 ec76064_1803_1_211) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (B : Real) ↦ ec76064_1803_1_1212 I ec_h0 B

omit [Fintype I] in
theorem ec76064_1803_1_1416 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_1165 I ec_h0 B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_1165 I ec_h0 B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (B : Real) ↦ ec76064_1803_1_1169 I ec_h0 B

omit [Fintype I] in
theorem ec76064_1803_1_1419 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 76604) ec76064_1803_1_521 (ec76064_1803_1_1119 I ec_h0 B) ec76064_1803_1_493 (ec76064_1803_1_1117 I ec_h0 B) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (B : Real) ↦ ec76064_1803_1_1195 I ec_h0 B

omit [Fintype I] in
theorem ec76064_1803_1_1420 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 76604) ec76064_1803_1_521 (ec76064_1803_1_1119 I ec_h0 B) ec76064_1803_1_521 (ec76064_1803_1_1119 I ec_h0 B) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (B : Real) ↦ ec76064_1803_1_1127 I ec_h0 B

omit [Fintype I] in
theorem ec76064_1803_1_1422 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 76604) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 76604) ec76064_1803_1_521 (ec76064_1803_1_1119 I ec_h0 B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 76604) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 76604) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 76604) ec76064_1803_1_521 (ec76064_1803_1_1119 I ec_h0 B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_1803_1_521 d) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (B : Real) ↦ ec76064_1803_1_1126 I ec_h0 B

omit [Fintype I] in
theorem ec76064_1803_1_1423 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (B : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1803_1_1165 I ec_h0 B) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1803_1_1165 I ec_h0 B) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1803_1_1165 I ec_h0 B) (Nat.add k l) (Bool.or s t) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (B : Real) ↦ ec76064_1803_1_1168 I ec_h0 B

omit [Fintype I] in
theorem ec76064_1803_1_1424 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 38000292791841676369600) ec76064_1803_1_532 (ec76064_1803_1_1155 I ec_h0 B) ec76064_1803_1_302 (ec76064_1803_1_1107 I ec_h0) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (B : Real) ↦ ec76064_1803_1_1218 I ec_h0 B

omit [Fintype I] in
theorem ec76064_1803_1_1426 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 76604) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 76604) ec76064_1803_1_521 (ec76064_1803_1_1119 I ec_h0 B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 76604) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 76604) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 76604) ec76064_1803_1_521 (ec76064_1803_1_1119 I ec_h0 B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_1803_1_521 d) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (B : Real) ↦ ec76064_1803_1_1124 I ec_h0 B

omit [Fintype I] in
theorem ec76064_1803_1_1427 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 38000292791841676369600) ec76064_1803_1_532 (ec76064_1803_1_1155 I ec_h0 B)) (ec76064_1803_1_525 B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_1803_1_532 ec76064_1803_1_485) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (B : Real) ↦ ec76064_1803_1_1211 I ec_h0 B

omit [Fintype I] in
theorem ec76064_1803_1_1431 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (B : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) B → Not (@LE.le.{0} Real Real.instLE (ec76064_1803_1_813 I ec_h0) (ec76064_1803_1_542 B)) → @LT.lt.{0} Real Real.instLT ec76064_1803_1_166 (ec76064_1803_1_1352 I ec_h0) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (B : Real) (hB : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) B) (h : Not (@LE.le.{0} Real Real.instLE (ec76064_1803_1_813 I ec_h0) (ec76064_1803_1_542 B))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 6103160) ec76064_1803_1_224 (ec76064_1803_1_1069 I ec_h0) (Nat.add ec76064_1803_1_672 ec76064_1803_1_960) ec76064_1803_1_166 (ec76064_1803_1_1352 I ec_h0) (Nat.mul (nat_lit 1525753) ec76064_1803_1_314) (Nat.mul (nat_lit 10) ec76064_1803_1_522) (ec76064_1803_1_1308 I ec_h0 (nat_lit 1525753) (ec76064_1803_1_1274 I ec_h0)) (ec76064_1803_1_1287 I ec_h0 (ec76064_1803_1_1294 I ec_h0) ec76064_1803_1_522 (nat_lit 10) (ec76064_1803_1_1272 I ec_h0 ec76064_1803_1_144 (ec76064_1803_1_1294 I ec_h0) (ec76064_1803_1_1383 I ec_h0) (ec76064_1803_1_1276 I ec_h0))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec76064_1803_1_1366 I ec_h0 ec76064_1803_1_672 ec76064_1803_1_960 Bool.true Bool.true (ec76064_1803_1_1340 I ec_h0 ec76064_1803_1_104 ec76064_1803_1_187 ec76064_1803_1_503 ec76064_1803_1_433 (ec76064_1803_1_1287 I ec_h0 ec76064_1803_1_42 ec76064_1803_1_467 (nat_lit 10) (ec76064_1803_1_1272 I ec_h0 ec76064_1803_1_51 ec76064_1803_1_42 (ec76064_1803_1_1389 I ec_h0) (ec76064_1803_1_1399 I ec_h0))) (ec76064_1803_1_1308 I ec_h0 (nat_lit 7) (ec76064_1803_1_1274 I ec_h0)) ec76064_1803_1_1221) (ec76064_1803_1_1366 I ec_h0 ec76064_1803_1_659 ec76064_1803_1_800 Bool.true Bool.false (ec76064_1803_1_1386 I ec_h0 ec76064_1803_1_632 Bool.true (nat_lit 9) (ec76064_1803_1_1340 I ec_h0 ec76064_1803_1_192 (ec76064_1803_1_1284 I ec_h0) ec76064_1803_1_396 ec76064_1803_1_432 (ec76064_1803_1_1287 I ec_h0 ec76064_1803_1_95 ec76064_1803_1_304 (nat_lit 152576) (ec76064_1803_1_1272 I ec_h0 (nat_lit 1) ec76064_1803_1_95 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 6103160)) (ec76064_1803_1_1198 I ec_h0))) (ec76064_1803_1_1304 I ec_h0 ec76064_1803_1_3 (ec76064_1803_1_1284 I ec_h0) ec76064_1803_1_299 (ec76064_1803_1_1375 I ec_h0)) (ec76064_1803_1_1262 I ec_h0 B hB (ec76064_1803_1_1430 I ec_h0 B h)))) (ec76064_1803_1_1386 I ec_h0 ec76064_1803_1_778 Bool.false (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec76064_1803_1_1373 I ec_h0) (ec76064_1803_1_1284 I ec_h0) (ec76064_1803_1_1273 I ec_h0) ec76064_1803_1_460 ec76064_1803_1_697 (ec76064_1803_1_1272 I ec_h0 ec76064_1803_1_3 (ec76064_1803_1_1284 I ec_h0) ec76064_1803_1_299 (ec76064_1803_1_1375 I ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec76064_1803_1_1373 I ec_h0) (ec76064_1803_1_1294 I ec_h0) ec76064_1803_1_42 ec76064_1803_1_518 ec76064_1803_1_487 (ec76064_1803_1_1304 I ec_h0 ec76064_1803_1_144 (ec76064_1803_1_1294 I ec_h0) (ec76064_1803_1_1383 I ec_h0) (ec76064_1803_1_1276 I ec_h0)) (ec76064_1803_1_1304 I ec_h0 ec76064_1803_1_51 ec76064_1803_1_42 (ec76064_1803_1_1389 I ec_h0) (ec76064_1803_1_1399 I ec_h0))) (ec76064_1803_1_1350 I ec_h0)))))

omit [Fintype I] in
theorem ec76064_1803_1_1432 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (B : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) B → Not (@LE.le.{0} Real Real.instLE (ec76064_1803_1_813 I ec_h0) (ec76064_1803_1_542 B)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_1803_1_1311 I ec_h0) ec76064_1803_1_617)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec76064_1803_1_1311 I ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec76064_1803_1_617)) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (B : Real) (hB : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) B) (h : Not (@LE.le.{0} Real Real.instLE (ec76064_1803_1_813 I ec_h0) (ec76064_1803_1_542 B))) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec76064_1803_1_1311 I ec_h0) ec76064_1803_1_617).2.2.2.2.2.2.2.2.2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec76064_1803_1_1294 I ec_h0) (ec76064_1803_1_1275 I ec_h0) (ec76064_1803_1_141 (ec76064_1803_1_860 I ec_h0) (ec76064_1803_1_568 ec76064_1803_1_389) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec76064_1803_1_1294 I ec_h0) (nat_lit 0) ec76064_1803_1_215 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec76064_1803_1_1298 I ec_h0)) (ec76064_1803_1_1343 I ec_h0 ec76064_1803_1_41 (ec76064_1803_1_1294 I ec_h0) ec76064_1803_1_353 (ec76064_1803_1_1283 I ec_h0)) (nat_lit 9) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec76064_1803_1_1298 I ec_h0) ec76064_1803_1_554 ec76064_1803_1_389 Bool.true Bool.true (ec76064_1803_1_1320 I ec_h0 ec76064_1803_1_166 (ec76064_1803_1_1352 I ec_h0) ec76064_1803_1_244 ec76064_1803_1_298 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec76064_1803_1_1298 I ec_h0) ec76064_1803_1_95 ec76064_1803_1_127 (nat_lit 1525753) (ec76064_1803_1_1343 I ec_h0 (nat_lit 1) ec76064_1803_1_95 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 6103052)) (ec76064_1803_1_1322 I ec_h0))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec76064_1803_1_1298 I ec_h0) (ec76064_1803_1_1294 I ec_h0) ec76064_1803_1_236 (nat_lit 10) (ec76064_1803_1_1315 I ec_h0 ec76064_1803_1_41 (ec76064_1803_1_1294 I ec_h0) ec76064_1803_1_353 (ec76064_1803_1_1283 I ec_h0))) (ec76064_1803_1_1431 I ec_h0 B hB h)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec76064_1803_1_1298 I ec_h0) ec76064_1803_1_226 Bool.true (nat_lit 1525752) (ec76064_1803_1_1320 I ec_h0 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec76064_1803_1_95 (nat_lit 0) ec76064_1803_1_126 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec76064_1803_1_1298 I ec_h0)) (ec76064_1803_1_1315 I ec_h0 (nat_lit 1) ec76064_1803_1_95 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 6103052)) (ec76064_1803_1_1322 I ec_h0)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe (ec76064_1803_1_1294 I ec_h0) (ec76064_1803_1_1275 I ec_h0) (ec76064_1803_1_1370 I ec_h0)))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_177 :
    Nat :=
  ec76064_2162_1_147 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_232 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_2162_1_192

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_248 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_2162_1_192

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_254 :
    Nat :=
  Nat.add (nat_lit 0) ec76064_2162_1_177

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_292 :
    Nat :=
  ec76064_2162_1_232 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_302 :
    Nat :=
  ec76064_2162_1_248 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_368 :
    Nat :=
  Nat.add (nat_lit 0) ec76064_2162_1_302

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_385 :
    Nat :=
  Nat.mul (nat_lit 425) ec76064_2162_1_292

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_392 :
    Nat :=
  ec76064_2162_1_232 ec76064_2162_1_52

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_412 :
    Nat :=
  ec76064_2162_1_248 ec76064_2162_1_52

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_466 :
    Nat :=
  ec76064_2162_1_248 ec76064_2162_1_133

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_470 :
    Nat :=
  Nat.add ec76064_2162_1_392 (nat_lit 0)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_471 :
    Nat :=
  ec76064_2162_1_232 ec76064_2162_1_133

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_495 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1699)) ec76064_2162_1_368

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_503 :
    Nat :=
  Nat.mul (nat_lit 128) ec76064_2162_1_466

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_516 :
    Nat :=
  Nat.mul (nat_lit 4) ec76064_2162_1_471

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_539 :
    Nat :=
  ec76064_2162_1_40 ec76064_2162_1_470

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_712 :
    Nat :=
  Nat.add ec76064_2162_1_385 ec76064_2162_1_503

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_721 :
    Nat :=
  Nat.add ec76064_2162_1_516 ec76064_2162_1_412

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_755 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 3)) ec76064_2162_1_712

omit [Fintype I] in
theorem ec76064_2162_1_905 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec76064_2162_1_99 ec76064_2162_1_814 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec76064_2162_1_99 ec76064_2162_1_814) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_2162_1_99 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 44) ec76064_2162_1_99 ec76064_2162_1_814

omit [Fintype I] in
theorem ec76064_2162_1_910 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec76064_2162_1_99 ec76064_2162_1_814 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec76064_2162_1_99 ec76064_2162_1_814) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_2162_1_99 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 44) ec76064_2162_1_99 ec76064_2162_1_814

omit [Fintype I] in
theorem ec76064_2162_1_914 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec76064_2162_1_99 ec76064_2162_1_814 ec76064_2162_1_99 ec76064_2162_1_814 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 44) ec76064_2162_1_99 ec76064_2162_1_814

omit [Fintype I] in
theorem ec76064_2162_1_1070 :
    ∀ (K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9360) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9360) ec76064_2162_1_192 (ec76064_2162_1_949 K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9360) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9360) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9360) ec76064_2162_1_192 (ec76064_2162_1_949 K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_2162_1_192 d) :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 9360) ec76064_2162_1_192 (ec76064_2162_1_949 K)

omit [Fintype I] in
theorem ec76064_2162_1_1076 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3236) ec76064_2162_1_296 ec76064_2162_1_929 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3236) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3236) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3236) ec76064_2162_1_296 ec76064_2162_1_929) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_2162_1_296 d) :=
  ec76064_2162_1_405 ec76064_2162_1_929

omit [Fintype I] in
theorem ec76064_2162_1_1077 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3236) ec76064_2162_1_296 ec76064_2162_1_929 ec76064_2162_1_296 ec76064_2162_1_929 :=
  ec76064_2162_1_393 ec76064_2162_1_929

omit [Fintype I] in
theorem ec76064_2162_1_1082 :
    ∀ (K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9360) ec76064_2162_1_192 (ec76064_2162_1_949 K) ec76064_2162_1_192 (ec76064_2162_1_949 K) :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 9360) ec76064_2162_1_192 (ec76064_2162_1_949 K)

omit [Fintype I] in
theorem ec76064_2162_1_1084 :
    ∀ (K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9360) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9360) ec76064_2162_1_192 (ec76064_2162_1_949 K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9360) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9360) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9360) ec76064_2162_1_192 (ec76064_2162_1_949 K)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_2162_1_192 d) :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 9360) ec76064_2162_1_192 (ec76064_2162_1_949 K)

omit [Fintype I] in
theorem ec76064_2162_1_1087 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3236) ec76064_2162_1_296 ec76064_2162_1_929 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3236) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3236) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3236) ec76064_2162_1_296 ec76064_2162_1_929 d t :=
  ec76064_2162_1_401 ec76064_2162_1_929

omit [Fintype I] in
theorem ec76064_2162_1_1092 :
    ∀ (K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9360) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9360) ec76064_2162_1_192 (ec76064_2162_1_949 K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9360) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9360) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9360) ec76064_2162_1_192 (ec76064_2162_1_949 K) d t :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 9360) ec76064_2162_1_192 (ec76064_2162_1_949 K)

omit [Fintype I] in
theorem ec76064_2162_1_1097 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3236) ec76064_2162_1_296 ec76064_2162_1_929 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3236) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3236) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3236) ec76064_2162_1_296 ec76064_2162_1_929) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_2162_1_296 d) :=
  ec76064_2162_1_408 ec76064_2162_1_929

omit [Fintype I] in
theorem ec76064_2162_1_1098 :
    ∀ (K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1088 K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1088 K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec76064_2162_1_1088 K)

omit [Fintype I] in
theorem ec76064_2162_1_1102 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec76064_2162_1_1095 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec76064_2162_1_1095 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec76064_2162_1_1095

omit [Fintype I] in
theorem ec76064_2162_1_1103 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec76064_2162_1_1095 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec76064_2162_1_1095 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec76064_2162_1_1095

omit [Fintype I] in
theorem ec76064_2162_1_1105 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec76064_2162_1_1095 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec76064_2162_1_1095 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec76064_2162_1_1095

omit [Fintype I] in
theorem ec76064_2162_1_1109 :
    ∀ (K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec76064_2162_1_179 (ec76064_2162_1_956 K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2724) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2724) ec76064_2162_1_179 (ec76064_2162_1_956 K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_2162_1_179 d) :=
  fun (K : Real) ↦ ec76064_2162_1_287 (ec76064_2162_1_956 K)

omit [Fintype I] in
theorem ec76064_2162_1_1113 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec76064_2162_1_1095 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec76064_2162_1_1095 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec76064_2162_1_1095 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec76064_2162_1_1095

omit [Fintype I] in
theorem ec76064_2162_1_1114 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec76064_2162_1_1095 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec76064_2162_1_1095 y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec76064_2162_1_1095 (Nat.add k l) Bool.false :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec76064_2162_1_1095

omit [Fintype I] in
theorem ec76064_2162_1_1115 :
    ∀ (K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec76064_2162_1_179 (ec76064_2162_1_956 K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2724) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec76064_2162_1_179 (ec76064_2162_1_956 K) d t :=
  fun (K : Real) ↦ ec76064_2162_1_295 (ec76064_2162_1_956 K)

omit [Fintype I] in
theorem ec76064_2162_1_1116 :
    ∀ (K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec76064_2162_1_179 (ec76064_2162_1_956 K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2724) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2724) ec76064_2162_1_179 (ec76064_2162_1_956 K)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_2162_1_179 d) :=
  fun (K : Real) ↦ ec76064_2162_1_270 (ec76064_2162_1_956 K)

omit [Fintype I] in
theorem ec76064_2162_1_1117 :
    ∀ (K : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1088 K) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1088 K) (Nat.mul (Nat.succ n) k) s :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec76064_2162_1_1088 K)

omit [Fintype I] in
theorem ec76064_2162_1_1118 :
    ∀ (K x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1088 K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1088 K) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1088 K) (Nat.add k l) Bool.true :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec76064_2162_1_1088 K)

omit [Fintype I] in
theorem ec76064_2162_1_1119 :
    ∀ (K : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1088 K) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1088 K) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1088 K) (Nat.add k l) (Bool.or s t) :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec76064_2162_1_1088 K)

omit [Fintype I] in
theorem ec76064_2162_1_1121 :
    ∀ (K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec76064_2162_1_179 (ec76064_2162_1_956 K) ec76064_2162_1_179 (ec76064_2162_1_956 K) :=
  fun (K : Real) ↦ ec76064_2162_1_310 (ec76064_2162_1_956 K)

omit [Fintype I] in
theorem ec76064_2162_1_1124 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec76064_2162_1_179 ec76064_2162_1_1004 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2724) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2724) ec76064_2162_1_179 ec76064_2162_1_1004) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_2162_1_179 d) :=
  ec76064_2162_1_287 ec76064_2162_1_1004

omit [Fintype I] in
theorem ec76064_2162_1_1129 :
    ∀ (K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1099 K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1099 K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec76064_2162_1_1099 K)

omit [Fintype I] in
theorem ec76064_2162_1_1130 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec76064_2162_1_163 ec76064_2162_1_999 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5776) ec76064_2162_1_163 ec76064_2162_1_999) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_2162_1_163 d) :=
  ec76064_2162_1_253 ec76064_2162_1_999

omit [Fintype I] in
theorem ec76064_2162_1_1132 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec76064_2162_1_163 ec76064_2162_1_999 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec76064_2162_1_163 ec76064_2162_1_999 d t :=
  ec76064_2162_1_261 ec76064_2162_1_999

omit [Fintype I] in
theorem ec76064_2162_1_1133 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec76064_2162_1_179 ec76064_2162_1_1004 ec76064_2162_1_179 ec76064_2162_1_1004 :=
  ec76064_2162_1_310 ec76064_2162_1_1004

omit [Fintype I] in
theorem ec76064_2162_1_1134 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec76064_2162_1_163 ec76064_2162_1_999 ec76064_2162_1_163 ec76064_2162_1_999 :=
  ec76064_2162_1_263 ec76064_2162_1_999

omit [Fintype I] in
theorem ec76064_2162_1_1136 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec76064_2162_1_179 ec76064_2162_1_1004 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2724) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2724) ec76064_2162_1_179 ec76064_2162_1_1004) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_2162_1_179 d) :=
  ec76064_2162_1_270 ec76064_2162_1_1004

omit [Fintype I] in
theorem ec76064_2162_1_1139 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec76064_2162_1_163 ec76064_2162_1_999 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5776) ec76064_2162_1_163 ec76064_2162_1_999) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_2162_1_163 d) :=
  ec76064_2162_1_329 ec76064_2162_1_999

omit [Fintype I] in
theorem ec76064_2162_1_1140 :
    ∀ (K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1099 K) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1099 K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec76064_2162_1_1099 K)

omit [Fintype I] in
theorem ec76064_2162_1_1147 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec76064_2162_1_179 ec76064_2162_1_1004 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2724) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec76064_2162_1_179 ec76064_2162_1_1004 d t :=
  ec76064_2162_1_295 ec76064_2162_1_1004

omit [Fintype I] in
theorem ec76064_2162_1_1150 :
    ∀ (K x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1099 K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1099 K) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1099 K) (Nat.add k l) Bool.false :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec76064_2162_1_1099 K)

omit [Fintype I] in
theorem ec76064_2162_1_1151 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec76064_2162_1_1145 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec76064_2162_1_1145 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec76064_2162_1_1145

omit [Fintype I] in
theorem ec76064_2162_1_1154 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec76064_2162_1_1149 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec76064_2162_1_1149 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec76064_2162_1_1149

omit [Fintype I] in
theorem ec76064_2162_1_1160 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec76064_2162_1_1149 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec76064_2162_1_1149 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec76064_2162_1_1149

omit [Fintype I] in
theorem ec76064_2162_1_1162 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec76064_2162_1_1145 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec76064_2162_1_1145 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec76064_2162_1_1145

omit [Fintype I] in
theorem ec76064_2162_1_1165 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec76064_2162_1_1149 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec76064_2162_1_1149 y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec76064_2162_1_1149 (Nat.add k l) Bool.false :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec76064_2162_1_1149

omit [Fintype I] in
theorem ec76064_2162_1_1177 :
    ∀ (K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec76064_2162_1_105 (ec76064_2162_1_1054 K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) ec76064_2162_1_105 (ec76064_2162_1_1054 K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_2162_1_105 d) :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 8) ec76064_2162_1_105 (ec76064_2162_1_1054 K)

omit [Fintype I] in
theorem ec76064_2162_1_1181 :
    ∀ (K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec76064_2162_1_105 (ec76064_2162_1_1054 K) ec76064_2162_1_105 (ec76064_2162_1_1054 K) :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 8) ec76064_2162_1_105 (ec76064_2162_1_1054 K)

omit [Fintype I] in
theorem ec76064_2162_1_1185 :
    ∀ (K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec76064_2162_1_105 (ec76064_2162_1_1054 K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) ec76064_2162_1_105 (ec76064_2162_1_1054 K)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_2162_1_105 d) :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 8) ec76064_2162_1_105 (ec76064_2162_1_1054 K)

omit [Fintype I] in
theorem ec76064_2162_1_1193 :
    ∀ (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1179 K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec76064_2162_1_1179 K)

omit [Fintype I] in
theorem ec76064_2162_1_1441 :
    ∀ (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1099 K) ec76064_2162_1_722 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1099 K) ec76064_2162_1_738 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1099 K) (Nat.add ec76064_2162_1_722 ec76064_2162_1_738) (Bool.or Bool.false Bool.false) :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec76064_2162_1_1099 K) ec76064_2162_1_722 ec76064_2162_1_738 Bool.false Bool.false

omit [Fintype I] in
theorem ec76064_2162_1_1445 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec76064_2162_1_1145 ec76064_2162_1_722 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec76064_2162_1_1145 ec76064_2162_1_738 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec76064_2162_1_1145 (Nat.add ec76064_2162_1_722 ec76064_2162_1_738) (Bool.or Bool.false Bool.false) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec76064_2162_1_1145 ec76064_2162_1_722 ec76064_2162_1_738 Bool.false Bool.false

omit [Fintype I] in
theorem ec76064_2162_1_1453 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec76064_2162_1_99 ec76064_2162_1_814 ec76064_2162_1_74 ec76064_2162_1_380 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 44) ec76064_2162_1_99 ec76064_2162_1_814 ec76064_2162_1_74 ec76064_2162_1_585 ec76064_2162_1_380 ec76064_2162_1_914

omit [Fintype I] in
theorem ec76064_2162_1_1565 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3236) ec76064_2162_1_296 ec76064_2162_1_929 ec76064_2162_1_207 ec76064_2162_1_769 :=
  ec76064_2162_1_1087 ec76064_2162_1_207 ec76064_2162_1_91 ec76064_2162_1_769 ec76064_2162_1_1077

omit [Fintype I] in
theorem ec76064_2162_1_1580 :
    ∀ (K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9360) ec76064_2162_1_192 (ec76064_2162_1_949 K) ec76064_2162_1_133 (ec76064_2162_1_829 K) :=
  fun (K : Real) ↦ ec76064_2162_1_1092 K ec76064_2162_1_133 (ec76064_2162_1_15 K) (ec76064_2162_1_829 K) (ec76064_2162_1_1082 K)

omit [Fintype I] in
theorem ec76064_2162_1_1588 :
    ∀ (K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec76064_2162_1_179 (ec76064_2162_1_956 K) ec76064_2162_1_119 (ec76064_2162_1_595 K) :=
  fun (K : Real) ↦ ec76064_2162_1_1115 K ec76064_2162_1_119 ec76064_2162_1_640 (ec76064_2162_1_595 K) (ec76064_2162_1_1121 K)

omit [Fintype I] in
theorem ec76064_2162_1_1599 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec76064_2162_1_163 ec76064_2162_1_999 ec76064_2162_1_140 ec76064_2162_1_616 :=
  ec76064_2162_1_1132 ec76064_2162_1_140 ec76064_2162_1_634 ec76064_2162_1_616 ec76064_2162_1_1134

omit [Fintype I] in
theorem ec76064_2162_1_1601 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec76064_2162_1_179 ec76064_2162_1_1004 ec76064_2162_1_119 ec76064_2162_1_831 :=
  ec76064_2162_1_1147 ec76064_2162_1_119 ec76064_2162_1_95 ec76064_2162_1_831 ec76064_2162_1_1133

omit [Fintype I] in
theorem ec76064_2162_1_1629 :
    ∀ (K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec76064_2162_1_105 (ec76064_2162_1_1054 K) ec76064_2162_1_7 (ec76064_2162_1_730 K) :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 8) ec76064_2162_1_105 (ec76064_2162_1_1054 K) ec76064_2162_1_7 (ec76064_2162_1_612 K) (ec76064_2162_1_730 K) (ec76064_2162_1_1181 K)

omit [Fintype I] in
theorem ec76064_2162_1_1706 :
    ∀ (K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec76064_2162_1_179 (ec76064_2162_1_956 K) ec76064_2162_1_13 ec76064_2162_1_354 :=
  fun (K : Real) ↦ ec76064_2162_1_1115 K ec76064_2162_1_13 (ec76064_2162_1_15 K) ec76064_2162_1_354 (ec76064_2162_1_1588 K)

omit [Fintype I] in
theorem ec76064_2162_1_1710 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec76064_2162_1_163 ec76064_2162_1_999 ec76064_2162_1_58 ec76064_2162_1_289 :=
  ec76064_2162_1_1132 ec76064_2162_1_58 ec76064_2162_1_150 ec76064_2162_1_289 ec76064_2162_1_1599

omit [Fintype I] in
theorem ec76064_2162_1_1712 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3236) ec76064_2162_1_296 ec76064_2162_1_929 ec76064_2162_1_141 ec76064_2162_1_607 :=
  ec76064_2162_1_1087 ec76064_2162_1_141 ec76064_2162_1_95 ec76064_2162_1_607 ec76064_2162_1_1565

omit [Fintype I] in
theorem ec76064_2162_1_1718 :
    ∀ (K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9360) ec76064_2162_1_192 (ec76064_2162_1_949 K) ec76064_2162_1_52 ec76064_2162_1_364 :=
  fun (K : Real) ↦ ec76064_2162_1_1092 K ec76064_2162_1_52 (ec76064_2162_1_612 K) ec76064_2162_1_364 (ec76064_2162_1_1580 K)

omit [Fintype I] in
theorem ec76064_2162_1_1726 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec76064_2162_1_179 ec76064_2162_1_1004 ec76064_2162_1_13 ec76064_2162_1_354 :=
  ec76064_2162_1_1147 ec76064_2162_1_13 ec76064_2162_1_640 ec76064_2162_1_354 ec76064_2162_1_1601

omit [Fintype I] in
theorem ec76064_2162_1_1758 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3236) ec76064_2162_1_296 ec76064_2162_1_929 ec76064_2162_1_49 ec76064_2162_1_281 :=
  ec76064_2162_1_1087 ec76064_2162_1_49 ec76064_2162_1_150 ec76064_2162_1_281 ec76064_2162_1_1712

omit [Fintype I] in
theorem ec76064_2162_1_1761 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3236) ec76064_2162_1_296 ec76064_2162_1_929) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec76064_2162_1_150) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_2162_1_296 ec76064_2162_1_49) :=
  ec76064_2162_1_1076 ec76064_2162_1_49 ec76064_2162_1_150 ec76064_2162_1_281 ec76064_2162_1_1712

omit [Fintype I] in
theorem ec76064_2162_1_1851 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec76064_2162_1_1145 (Nat.mul (Nat.succ (nat_lit 127)) ec76064_2162_1_695) Bool.false :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec76064_2162_1_1145 ec76064_2162_1_695 Bool.false (nat_lit 127) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec76064_2162_1_1145 ec76064_2162_1_95 ec76064_2162_1_640 ec76064_2162_1_463 ec76064_2162_1_386 (ec76064_2162_1_1124 ec76064_2162_1_119 ec76064_2162_1_95 ec76064_2162_1_831 ec76064_2162_1_1133) (ec76064_2162_1_1136 ec76064_2162_1_13 ec76064_2162_1_640 ec76064_2162_1_354 ec76064_2162_1_1601) ec76064_2162_1_705)

omit [Fintype I] in
theorem ec76064_2162_1_1879 :
    @LE.le.{0} Real Real.instLE ec76064_2162_1_243 ec76064_2162_1_143 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec76064_2162_1_1145 (Nat.add ec76064_2162_1_395 ec76064_2162_1_506) Bool.false :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec76064_2162_1_1145 ec76064_2162_1_243 ec76064_2162_1_143 ec76064_2162_1_395 ec76064_2162_1_506 (ec76064_2162_1_1162 ec76064_2162_1_150 ec76064_2162_1_279 (nat_lit 425) (ec76064_2162_1_1124 (nat_lit 1) ec76064_2162_1_150 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2724)) ec76064_2162_1_1726)) (ec76064_2162_1_1151 ec76064_2162_1_95 ec76064_2162_1_465 (nat_lit 128) (ec76064_2162_1_1136 ec76064_2162_1_119 ec76064_2162_1_95 ec76064_2162_1_831 ec76064_2162_1_1133))

omit [Fintype I] in
theorem ec76064_2162_1_1881 :
    ∀ (K : Real), @LE.le.{0} Real Real.instLE ec76064_2162_1_243 ec76064_2162_1_672 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1099 K) (Nat.add ec76064_2162_1_395 ec76064_2162_1_506) Bool.false :=
  fun (K : Real) ↦ ec76064_2162_1_1150 K ec76064_2162_1_243 ec76064_2162_1_672 ec76064_2162_1_395 ec76064_2162_1_506 (ec76064_2162_1_1129 K ec76064_2162_1_150 ec76064_2162_1_279 (nat_lit 425) (ec76064_2162_1_1109 K (nat_lit 1) ec76064_2162_1_150 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2724)) (ec76064_2162_1_1706 K))) (ec76064_2162_1_1140 K ec76064_2162_1_640 ec76064_2162_1_465 (nat_lit 128) (ec76064_2162_1_1116 K ec76064_2162_1_119 ec76064_2162_1_640 (ec76064_2162_1_595 K) (ec76064_2162_1_1121 K)))

omit [Fintype I] in
theorem ec76064_2162_1_1893 :
    ∀ (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2724) ec76064_2162_1_179 (ec76064_2162_1_956 K)) ec76064_2162_1_1111 Bool.false → @LE.le.{0} Real Real.instLE ec76064_2162_1_243 (ec76064_2162_1_120 K) :=
  fun (K : Real) ↦ ec76064_2162_1_277 (ec76064_2162_1_956 K) ec76064_2162_1_1111 ec76064_2162_1_243 (ec76064_2162_1_120 K) ec76064_2162_1_428 ec76064_2162_1_479 (ec76064_2162_1_1140 K ec76064_2162_1_150 ec76064_2162_1_278 (nat_lit 425) (ec76064_2162_1_1116 K (nat_lit 1) ec76064_2162_1_150 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2724)) (ec76064_2162_1_1706 K))) (ec76064_2162_1_1129 K (ec76064_2162_1_15 K) ec76064_2162_1_402 (nat_lit 128) (ec76064_2162_1_1109 K ec76064_2162_1_13 (ec76064_2162_1_15 K) ec76064_2162_1_354 (ec76064_2162_1_1588 K))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false

omit [Fintype I] in
theorem ec76064_2162_1_1900 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2724) ec76064_2162_1_179 ec76064_2162_1_1004) ec76064_2162_1_1111 Bool.false → @LE.le.{0} Real Real.instLE ec76064_2162_1_243 ec76064_2162_1_672 :=
  ec76064_2162_1_277 ec76064_2162_1_1004 ec76064_2162_1_1111 ec76064_2162_1_243 ec76064_2162_1_672 ec76064_2162_1_428 ec76064_2162_1_479 (ec76064_2162_1_1151 ec76064_2162_1_150 ec76064_2162_1_278 (nat_lit 425) (ec76064_2162_1_1136 (nat_lit 1) ec76064_2162_1_150 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2724)) ec76064_2162_1_1726)) (ec76064_2162_1_1162 ec76064_2162_1_640 ec76064_2162_1_402 (nat_lit 128) (ec76064_2162_1_1124 ec76064_2162_1_13 ec76064_2162_1_640 ec76064_2162_1_354 ec76064_2162_1_1601)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false

omit [Fintype I] in
theorem ec76064_2162_1_1939 :
    @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec76064_2162_1_585 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 44) ec76064_2162_1_99 ec76064_2162_1_814 (Nat.add ec76064_2162_1_436 ec76064_2162_1_599) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec76064_2162_1_585 (nat_lit 0) (ec76064_2162_1_157 ec76064_2162_1_74) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec76064_2162_1_907) (ec76064_2162_1_910 ec76064_2162_1_74 ec76064_2162_1_585 ec76064_2162_1_380 ec76064_2162_1_914) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec76064_2162_1_907 ec76064_2162_1_436 ec76064_2162_1_599 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec76064_2162_1_907 ec76064_2162_1_255 Bool.true (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec76064_2162_1_907 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec76064_2162_1_150 (nat_lit 0) ec76064_2162_1_196 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec76064_2162_1_907) (ec76064_2162_1_905 (nat_lit 1) ec76064_2162_1_150 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44)) ec76064_2162_1_1453) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec76064_2162_1_907 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec76064_2162_1_150) ec76064_2162_1_585 ec76064_2162_1_326 ec76064_2162_1_283 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec76064_2162_1_907 ec76064_2162_1_150 ec76064_2162_1_189 (nat_lit 10) (ec76064_2162_1_910 (nat_lit 1) ec76064_2162_1_150 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44)) ec76064_2162_1_1453)) (ec76064_2162_1_905 ec76064_2162_1_74 ec76064_2162_1_585 ec76064_2162_1_380 ec76064_2162_1_914) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec76064_2162_1_585 ec76064_2162_1_150 Bool.false (nat_lit 10) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10)))))

omit [Fintype I] in
theorem ec76064_2162_1_1942 :
    ∀ (K : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec76064_2162_1_585) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true K) :=
  fun (K : Real) (hK : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true ec76064_2162_1_585 K hK ec76064_2162_1_1939

omit [Fintype I] in
theorem ec76064_2162_1_1976 :
    ∀ (K : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1099 K) (Nat.mul (Nat.succ (nat_lit 127)) ec76064_2162_1_695) Bool.false :=
  fun (K : Real) (hK : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec76064_2162_1_1099 K) ec76064_2162_1_695 Bool.false (nat_lit 127) (ec76064_2162_1_1150 K ec76064_2162_1_640 (ec76064_2162_1_15 K) ec76064_2162_1_463 ec76064_2162_1_386 (ec76064_2162_1_1109 K ec76064_2162_1_119 ec76064_2162_1_640 (ec76064_2162_1_595 K) (ec76064_2162_1_1121 K)) (ec76064_2162_1_1116 K ec76064_2162_1_13 (ec76064_2162_1_15 K) ec76064_2162_1_354 (ec76064_2162_1_1588 K)) (ec76064_2162_1_1942 K hK))

omit [Fintype I] in
theorem ec76064_2162_1_2059 :
    ∀ (K : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1099 K) (Nat.add ec76064_2162_1_722 ec76064_2162_1_738) (Bool.or Bool.false Bool.false) :=
  fun (K : Real) (hK : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K) ↦ ec76064_2162_1_1441 K (ec76064_2162_1_1881 K (ec76064_2162_1_1900 (ec76064_2162_1_1445 (ec76064_2162_1_1879 (ec76064_2162_1_376 ec76064_2162_1_929 (Nat.add ec76064_2162_1_799 ec76064_2162_1_1319) ec76064_2162_1_243 ec76064_2162_1_143 (Nat.mul (nat_lit 425) ec76064_2162_1_487) (Nat.mul (nat_lit 128) ec76064_2162_1_519) (ec76064_2162_1_1103 ec76064_2162_1_150 ec76064_2162_1_487 (nat_lit 425) (ec76064_2162_1_1097 ec76064_2162_1_49 ec76064_2162_1_150 ec76064_2162_1_281 ec76064_2162_1_1712)) (ec76064_2162_1_1105 ec76064_2162_1_95 ec76064_2162_1_519 (nat_lit 128) (ec76064_2162_1_1076 ec76064_2162_1_141 ec76064_2162_1_95 ec76064_2162_1_607 ec76064_2162_1_1565)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (ec76064_2162_1_1113 ec76064_2162_1_799 ec76064_2162_1_1319 Bool.false Bool.false (ec76064_2162_1_1102 ec76064_2162_1_772 Bool.false (nat_lit 127) (ec76064_2162_1_1114 ec76064_2162_1_150 ec76064_2162_1_91 ec76064_2162_1_449 ec76064_2162_1_560 ec76064_2162_1_1761 (ec76064_2162_1_1097 ec76064_2162_1_207 ec76064_2162_1_91 ec76064_2162_1_769 ec76064_2162_1_1077) ec76064_2162_1_1457)) (ec76064_2162_1_1113 ec76064_2162_1_746 ec76064_2162_1_1028 Bool.false Bool.false (ec76064_2162_1_1114 ec76064_2162_1_221 ec76064_2162_1_151 ec76064_2162_1_526 ec76064_2162_1_481 (ec76064_2162_1_1105 ec76064_2162_1_150 ec76064_2162_1_449 (nat_lit 297) ec76064_2162_1_1761) (ec76064_2162_1_1103 ec76064_2162_1_88 ec76064_2162_1_416 (nat_lit 128) (ec76064_2162_1_1097 (nat_lit 1) ec76064_2162_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3236)) ec76064_2162_1_1758)) (ec76064_2162_1_322 ec76064_2162_1_999 (Nat.add ec76064_2162_1_737 ec76064_2162_1_715) ec76064_2162_1_221 ec76064_2162_1_151 (Nat.mul (nat_lit 297) ec76064_2162_1_373) (Nat.mul (nat_lit 128) ec76064_2162_1_317) (ec76064_2162_1_1160 ec76064_2162_1_150 ec76064_2162_1_373 (nat_lit 297) (ec76064_2162_1_1130 ec76064_2162_1_58 ec76064_2162_1_150 ec76064_2162_1_289 ec76064_2162_1_1599)) (ec76064_2162_1_1154 ec76064_2162_1_88 ec76064_2162_1_317 (nat_lit 128) (ec76064_2162_1_1139 (nat_lit 1) ec76064_2162_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5776)) ec76064_2162_1_1710)) (nat_lit 1) (@Eq.refl.{1} Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec76064_2162_1_1149 ec76064_2162_1_737 ec76064_2162_1_715 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec76064_2162_1_1149 ec76064_2162_1_688 Bool.false (nat_lit 593) (ec76064_2162_1_1165 ec76064_2162_1_150 ec76064_2162_1_634 ec76064_2162_1_397 ec76064_2162_1_454 (ec76064_2162_1_1139 ec76064_2162_1_58 ec76064_2162_1_150 ec76064_2162_1_289 ec76064_2162_1_1599) (ec76064_2162_1_1130 ec76064_2162_1_140 ec76064_2162_1_634 ec76064_2162_1_616 ec76064_2162_1_1134) ec76064_2162_1_1184)) (ec76064_2162_1_1165 ec76064_2162_1_676 ec76064_2162_1_148 ec76064_2162_1_536 ec76064_2162_1_424 (ec76064_2162_1_1154 ec76064_2162_1_634 ec76064_2162_1_445 (nat_lit 594) (ec76064_2162_1_1139 ec76064_2162_1_140 ec76064_2162_1_634 ec76064_2162_1_616 ec76064_2162_1_1134)) (ec76064_2162_1_1160 ec76064_2162_1_88 ec76064_2162_1_268 (nat_lit 256) (ec76064_2162_1_1130 (nat_lit 1) ec76064_2162_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5776)) ec76064_2162_1_1710)) ec76064_2162_1_442)))) (ec76064_2162_1_1102 ec76064_2162_1_996 Bool.false (nat_lit 127) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec76064_2162_1_1095 ec76064_2162_1_417 ec76064_2162_1_95 ec76064_2162_1_773 ec76064_2162_1_525 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM ec76064_2162_1_1095 ec76064_2162_1_159 ec76064_2162_1_88 ec76064_2162_1_601 ec76064_2162_1_420 (ec76064_2162_1_1105 ec76064_2162_1_91 ec76064_2162_1_577 (nat_lit 1) (ec76064_2162_1_1076 ec76064_2162_1_207 ec76064_2162_1_91 ec76064_2162_1_769 ec76064_2162_1_1077)) (ec76064_2162_1_1076 (nat_lit 1) ec76064_2162_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3236)) ec76064_2162_1_1758)) (ec76064_2162_1_1097 ec76064_2162_1_141 ec76064_2162_1_95 ec76064_2162_1_607 ec76064_2162_1_1565) ec76064_2162_1_438)))))) ec76064_2162_1_1851))) (ec76064_2162_1_1976 K hK)

omit [Fintype I] in
theorem ec76064_2162_1_2075 :
    ∀ (K : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K → @LE.le.{0} Real Real.instLE ec76064_2162_1_243 (ec76064_2162_1_120 K) :=
  fun (K : Real) (hK : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K) ↦ ec76064_2162_1_1893 K (ec76064_2162_1_2059 K hK)

omit [Fintype I] in
theorem ec76064_2162_1_2090 :
    ∀ (K : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1088 K) (Nat.add ec76064_2162_1_385 ec76064_2162_1_503) Bool.false :=
  fun (K : Real) (hK : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec76064_2162_1_1088 K) ec76064_2162_1_243 (ec76064_2162_1_120 K) ec76064_2162_1_385 ec76064_2162_1_503 (ec76064_2162_1_1098 K ec76064_2162_1_150 ec76064_2162_1_292 (nat_lit 425) (ec76064_2162_1_1070 K (nat_lit 1) ec76064_2162_1_150 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9360)) (ec76064_2162_1_1718 K))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec76064_2162_1_1088 K) (ec76064_2162_1_15 K) ec76064_2162_1_466 (nat_lit 128) (ec76064_2162_1_1084 K ec76064_2162_1_133 (ec76064_2162_1_15 K) (ec76064_2162_1_829 K) (ec76064_2162_1_1082 K))) (ec76064_2162_1_2075 K hK)

omit [Fintype I] in
theorem ec76064_2162_1_2092 :
    ∀ (K : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1088 K) (Nat.mul (Nat.succ (nat_lit 3)) ec76064_2162_1_712) Bool.false :=
  fun (K : Real) (hK : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K) ↦ ec76064_2162_1_1117 K ec76064_2162_1_712 Bool.false (nat_lit 3) (ec76064_2162_1_2090 K hK)

omit [Fintype I] in
theorem ec76064_2162_1_2094 :
    ∀ (K : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1088 K) ec76064_2162_1_539 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1088 K) (Nat.add ec76064_2162_1_755 ec76064_2162_1_539) (Bool.or Bool.false Bool.true) :=
  fun (K : Real) (hK : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K) ↦ ec76064_2162_1_1119 K ec76064_2162_1_755 ec76064_2162_1_539 Bool.false Bool.true (ec76064_2162_1_2092 K hK)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_121 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_3062_1_96

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_130 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_3062_1_96

omit [Fintype I] in
theorem ec76064_3062_1_136 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec76064_3062_1_96) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec76064_3062_1_96 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec76064_3062_1_96 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) ec76064_3062_1_96

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_139 :
    Nat :=
  ec76064_3062_1_130 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_142 :
    Nat :=
  ec76064_3062_1_121 (nat_lit 1)

omit [Fintype I] in
theorem ec76064_3062_1_146 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec76064_3062_1_96) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec76064_3062_1_96 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec76064_3062_1_96 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_3062_1_96 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) ec76064_3062_1_96

omit [Fintype I] in
theorem ec76064_3062_1_151 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec76064_3062_1_96), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec76064_3062_1_96 s ec76064_3062_1_96 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec76064_3062_1_96

omit [Fintype I] in
theorem ec76064_3062_1_161 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec76064_3062_1_96) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec76064_3062_1_96 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec76064_3062_1_96 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_3062_1_96 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec76064_3062_1_96

omit [Fintype I] in
theorem ec76064_3062_1_163 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec76064_3062_1_96) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec76064_3062_1_96 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec76064_3062_1_96 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 12) ec76064_3062_1_96 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec76064_3062_1_96 slots) k Bool.true → @LT.lt.{0} Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12) ec76064_3062_1_96

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_172 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_3062_1_160

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_173 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_3062_1_160

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_183 :
    Nat :=
  Nat.mul (nat_lit 2) ec76064_3062_1_139

omit [Fintype I] in
theorem ec76064_3062_1_184 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) ec76064_3062_1_160) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec76064_3062_1_160 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2724) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec76064_3062_1_160 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 2724) ec76064_3062_1_160

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_185 :
    Nat :=
  Nat.add (nat_lit 0) ec76064_3062_1_139

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_190 :
    Nat :=
  ec76064_3062_1_130 ec76064_3062_1_35

omit [Fintype I] in
theorem ec76064_3062_1_192 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) ec76064_3062_1_160), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec76064_3062_1_160 s ec76064_3062_1_160 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 2724) ec76064_3062_1_160

omit [Fintype I] in
theorem ec76064_3062_1_195 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) ec76064_3062_1_160) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec76064_3062_1_160 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2724) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2724) ec76064_3062_1_160 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_3062_1_160 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 2724) ec76064_3062_1_160

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_202 :
    Nat :=
  ec76064_3062_1_121 ec76064_3062_1_35

omit [Fintype I] in
theorem ec76064_3062_1_206 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) ec76064_3062_1_160) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec76064_3062_1_160 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2724) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2724) ec76064_3062_1_160 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_3062_1_160 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 2724) ec76064_3062_1_160

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_209 :
    Nat :=
  ec76064_3062_1_173 (nat_lit 1)

omit [Fintype I] in
theorem ec76064_3062_1_211 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) ec76064_3062_1_160) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2724) ec76064_3062_1_160 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2724) ec76064_3062_1_160 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 2724) ec76064_3062_1_160 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2724) ec76064_3062_1_160 slots) k s → @LE.le.{0} Real Real.instLE x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 2724) ec76064_3062_1_160

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_216 :
    Nat :=
  ec76064_3062_1_172 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_233 :
    Nat :=
  ec76064_3062_1_173 ec76064_3062_1_28

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_234 :
    Nat :=
  Nat.mul (nat_lit 2) ec76064_3062_1_190

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_236 :
    Nat :=
  Nat.mul (nat_lit 425) ec76064_3062_1_209

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_240 :
    Nat :=
  ec76064_3062_1_172 ec76064_3062_1_28

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_245 :
    Nat :=
  Nat.mul (nat_lit 425) ec76064_3062_1_216

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_267 :
    Nat :=
  Nat.add (nat_lit 0) ec76064_3062_1_190

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_303 :
    Nat :=
  Nat.mul (nat_lit 128) ec76064_3062_1_240

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_305 :
    Nat :=
  ec76064_3062_1_173 ec76064_3062_1_91

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_306 :
    Nat :=
  ec76064_3062_1_172 ec76064_3062_1_91

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_335 :
    Nat :=
  Nat.mul (nat_lit 128) ec76064_3062_1_305

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_370 :
    Nat :=
  Nat.add ec76064_3062_1_202 ec76064_3062_1_183

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_372 :
    Nat :=
  Nat.add ec76064_3062_1_142 ec76064_3062_1_234

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_417 :
    Nat :=
  Nat.add ec76064_3062_1_306 ec76064_3062_1_233

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_439 :
    Nat :=
  Nat.add ec76064_3062_1_245 ec76064_3062_1_335

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_442 :
    Nat :=
  ec76064_3062_1_11 ec76064_3062_1_417

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_461 :
    Nat :=
  Nat.add ec76064_3062_1_267 ec76064_3062_1_370

omit [Fintype I] in
theorem ec76064_3062_1_566 :
    ∀ (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec76064_3062_1_96 (ec76064_3062_1_515 m) ec76064_3062_1_96 (ec76064_3062_1_515 m) :=
  fun (m : Nat) ↦ ec76064_3062_1_151 (ec76064_3062_1_515 m)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_620 :
    Nat :=
  Nat.add ec76064_3062_1_439 ec76064_3062_1_442

omit [Fintype I] in
theorem ec76064_3062_1_626 :
    ∀ (K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec76064_3062_1_160 (ec76064_3062_1_567 K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2724) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec76064_3062_1_160 (ec76064_3062_1_567 K) d t :=
  fun (K : Real) ↦ ec76064_3062_1_184 (ec76064_3062_1_567 K)

omit [Fintype I] in
theorem ec76064_3062_1_631 :
    ∀ (K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec76064_3062_1_160 (ec76064_3062_1_567 K) ec76064_3062_1_160 (ec76064_3062_1_567 K) :=
  fun (K : Real) ↦ ec76064_3062_1_192 (ec76064_3062_1_567 K)

omit [Fintype I] in
theorem ec76064_3062_1_642 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec76064_3062_1_160 ec76064_3062_1_569 ec76064_3062_1_160 ec76064_3062_1_569 :=
  ec76064_3062_1_192 ec76064_3062_1_569

omit [Fintype I] in
theorem ec76064_3062_1_646 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec76064_3062_1_160 ec76064_3062_1_569 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2724) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec76064_3062_1_160 ec76064_3062_1_569 d t :=
  ec76064_3062_1_184 ec76064_3062_1_569

omit [Fintype I] in
theorem ec76064_3062_1_800 :
    ∀ (m : Nat) (K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec76064_3062_1_96 (ec76064_3062_1_792 m K) ec76064_3062_1_96 (ec76064_3062_1_792 m K) :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_151 (ec76064_3062_1_792 m K)

omit [Fintype I] in
theorem ec76064_3062_1_804 :
    ∀ (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec76064_3062_1_96 (ec76064_3062_1_515 m) ec76064_3062_1_35 (ec76064_3062_1_473 m) :=
  fun (m : Nat) ↦ ec76064_3062_1_136 (ec76064_3062_1_515 m) ec76064_3062_1_35 (OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.oddH m) (ec76064_3062_1_473 m) (ec76064_3062_1_566 m)

omit [Fintype I] in
theorem ec76064_3062_1_832 :
    ∀ (K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec76064_3062_1_160 (ec76064_3062_1_567 K) ec76064_3062_1_91 (ec76064_3062_1_367 K) :=
  fun (K : Real) ↦ ec76064_3062_1_626 K ec76064_3062_1_91 ec76064_3062_1_389 (ec76064_3062_1_367 K) (ec76064_3062_1_631 K)

omit [Fintype I] in
theorem ec76064_3062_1_836 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec76064_3062_1_160 ec76064_3062_1_569 ec76064_3062_1_91 ec76064_3062_1_499 :=
  ec76064_3062_1_646 ec76064_3062_1_91 ec76064_3062_1_74 ec76064_3062_1_499 ec76064_3062_1_642

omit [Fintype I] in
theorem ec76064_3062_1_864 :
    ∀ (m : Nat) (K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec76064_3062_1_96 (ec76064_3062_1_859 m K) ec76064_3062_1_96 (ec76064_3062_1_859 m K) :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_151 (ec76064_3062_1_859 m K)

omit [Fintype I] in
theorem ec76064_3062_1_876 :
    ∀ (K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec76064_3062_1_160 (ec76064_3062_1_567 K) ec76064_3062_1_28 ec76064_3062_1_237 :=
  fun (K : Real) ↦ ec76064_3062_1_626 K ec76064_3062_1_28 (ec76064_3062_1_40 K) ec76064_3062_1_237 (ec76064_3062_1_832 K)

omit [Fintype I] in
theorem ec76064_3062_1_884 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec76064_3062_1_160 ec76064_3062_1_569 ec76064_3062_1_28 ec76064_3062_1_237 :=
  ec76064_3062_1_646 ec76064_3062_1_28 ec76064_3062_1_389 ec76064_3062_1_237 ec76064_3062_1_836

omit [Fintype I] in
theorem ec76064_3062_1_900 :
    ∀ (m : Nat) (K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec76064_3062_1_96 (ec76064_3062_1_792 m K) ec76064_3062_1_35 (ec76064_3062_1_714 m K) :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_136 (ec76064_3062_1_792 m K) ec76064_3062_1_35 (ec76064_3062_1_531 m K) (ec76064_3062_1_714 m K) (ec76064_3062_1_800 m K)

omit [Fintype I] in
theorem ec76064_3062_1_917 :
    ∀ (m : Nat) (K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec76064_3062_1_96 (ec76064_3062_1_859 m K) ec76064_3062_1_35 (ec76064_3062_1_786 m K) :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_136 (ec76064_3062_1_859 m K) ec76064_3062_1_35 (ec76064_3062_1_735 m K) (ec76064_3062_1_786 m K) (ec76064_3062_1_864 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1314 :
    ∀ (m : Nat) (K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec76064_3062_1_96 (ec76064_3062_1_792 m K) ec76064_3062_1_35 (ec76064_3062_1_714 m K) :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_900 m K

omit [Fintype I] in
theorem ec76064_3062_1_1316 :
    ∀ (m : Nat) (K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec76064_3062_1_96 (ec76064_3062_1_792 m K) ec76064_3062_1_96 (ec76064_3062_1_792 m K) :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_800 m K

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_TransportParameters
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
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

@[reducible] noncomputable def ec74239_1292_1_149 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec74239_1292_1_25 ec74239_1292_1_145

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end


