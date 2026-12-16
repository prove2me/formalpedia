-- Prove2me | Definitions.hex_56.hex_ce.Def_OAIQ844VE150
-- name    : OAIQ844VE150
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T17:54:09.682718+00:00
-- url     : https://prove2.me/theorems/56cea833-4382-5d1a-a9c6-482e9b3e0ff5
-- title:
--   Definitions bundle OAIQ844VE150 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 274 declarations of OpenAI's Lean: 149 definitions and 125 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_944_1_100`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_944_1_101`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_944_1_102`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_944_1_103`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_944_1_104`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_944_1_108`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_944_1_109`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_944_1_111`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_944_1_112`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_944_1_113`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_944_1_114`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_944_1_115`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_944_1_116`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_944_1_117`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_944_1_118`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_944_1_120`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_944_1_121`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_944_1_122`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_944_1_124`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_944_1_125`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_944_1_127`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_944_1_130`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_944_1_132`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_944_1_133`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_944_1_138`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_944_1_140`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_944_1_148`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_944_1_149`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_944_1_150`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_944_1_151`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_944_1_152`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_944_1_153`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_944_1_154`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_944_1_155`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_944_1_157`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_944_1_158`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_944_1_159`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_944_1_160`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_944_1_162`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_944_1_164` and 109 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_ChartCertificate`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ChartCertificate.lean), [`EffectiveVojta_Jacobian_WittLengthThreshold`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/WittLengthThreshold.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE127`, `OAIQ844VE128`, `OAIQ844VE129`, `OAIQ844VE130`, `OAIQ844VE131` and `OAIQ844VE132` of this split.
--
--   **Imported by** (directly, in this split): the bundle `OAIQ844VE172`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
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
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Transvection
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
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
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
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.WittVector.Identities
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_c5.hex_dc.Def_OAIQ844VE127
import Definitions.hex_b5.hex_23.Def_OAIQ844VE128
import Definitions.hex_2e.hex_84.Def_OAIQ844VE129
import Definitions.hex_43.hex_8a.Def_OAIQ844VE130
import Definitions.hex_de.hex_25.Def_OAIQ844VE131
import Definitions.hex_d2.hex_21.Def_OAIQ844VE132

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_WittLengthThreshold
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instAddCommGroup _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instIsOrderedAddMonoid _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instLattice _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderZ _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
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
@[reducible] noncomputable def ec76064_1803_1_373 :
    Nat :=
  Nat.mul (nat_lit 5) ec76064_1803_1_222

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_392 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 49990631418)) ec76064_1803_1_237

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_560 :
    Nat :=
  Nat.add ec76064_1803_1_240 ec76064_1803_1_373

omit [Fintype I] in
theorem ec76064_1803_1_1433 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (B : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) B → Not (@LE.le.{0} Real Real.instLE (ec76064_1803_1_813 I ec_h0) (ec76064_1803_1_542 B)) → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec76064_1803_1_1311 I ec_h0) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (B : Real) (hB : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) B) (h : Not (@LE.le.{0} Real Real.instLE (ec76064_1803_1_813 I ec_h0) (ec76064_1803_1_542 B))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec76064_1803_1_1311 I ec_h0) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revEq (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec76064_1803_1_1311 I ec_h0) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec76064_1803_1_1292 I ec_h0) ec76064_1803_1_95 (ec76064_1803_1_660 I ec_h0).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 199962525716) ec76064_1803_1_83 (ec76064_1803_1_825 I ec_h0) (Nat.add ec76064_1803_1_560 ec76064_1803_1_392) ec76064_1803_1_95 (ec76064_1803_1_1292 I ec_h0) ec76064_1803_1_116 (ec76064_1803_1_87 ec76064_1803_1_4) (ec76064_1803_1_1319 I ec_h0) (ec76064_1803_1_1385 I ec_h0 ec76064_1803_1_4 (ec76064_1803_1_1292 I ec_h0) ec76064_1803_1_356 (ec76064_1803_1_1295 I ec_h0)) (nat_lit 4) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec76064_1803_1_1381 I ec_h0) ec76064_1803_1_560 ec76064_1803_1_392 Bool.true Bool.true (ec76064_1803_1_1344 I ec_h0 ec76064_1803_1_201 (ec76064_1803_1_1316 I ec_h0) ec76064_1803_1_240 ec76064_1803_1_373 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec76064_1803_1_1381 I ec_h0) ec76064_1803_1_95 ec76064_1803_1_118 (nat_lit 49990631424) (ec76064_1803_1_1385 I ec_h0 (nat_lit 1) ec76064_1803_1_95 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 199962525716)) (ec76064_1803_1_1110 I ec_h0))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec76064_1803_1_1381 I ec_h0) (ec76064_1803_1_1292 I ec_h0) ec76064_1803_1_222 (nat_lit 5) (ec76064_1803_1_907 I ec_h0 ec76064_1803_1_4 (ec76064_1803_1_1292 I ec_h0) ec76064_1803_1_356 (ec76064_1803_1_1295 I ec_h0))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 399969615912) ec76064_1803_1_112 (ec76064_1803_1_1016 I ec_h0) (Nat.add ec76064_1803_1_664 ec76064_1803_1_743) ec76064_1803_1_201 (ec76064_1803_1_1316 I ec_h0) (Nat.mul (nat_lit 49990631424) ec76064_1803_1_239) (Nat.mul (nat_lit 5) ec76064_1803_1_303) (ec76064_1803_1_1387 I ec_h0 (nat_lit 49990631424) (ec76064_1803_1_1337 I ec_h0)) (ec76064_1803_1_1396 I ec_h0 (ec76064_1803_1_1292 I ec_h0) ec76064_1803_1_303 (nat_lit 5) (ec76064_1803_1_1382 I ec_h0 ec76064_1803_1_23 (ec76064_1803_1_1292 I ec_h0) ec76064_1803_1_328 (ec76064_1803_1_1278 I ec_h0))) (nat_lit 1) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec76064_1803_1_1280 I ec_h0) ec76064_1803_1_664 ec76064_1803_1_743 Bool.true Bool.true (ec76064_1803_1_1327 I ec_h0 ec76064_1803_1_618 Bool.true (nat_lit 65535) (ec76064_1803_1_1324 I ec_h0 ec76064_1803_1_166 (ec76064_1803_1_1352 I ec_h0) ec76064_1803_1_371 ec76064_1803_1_474 (ec76064_1803_1_1396 I ec_h0 ec76064_1803_1_95 ec76064_1803_1_252 (nat_lit 1525753) (ec76064_1803_1_1382 I ec_h0 (nat_lit 1) ec76064_1803_1_95 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 399969615912)) (ec76064_1803_1_1181 I ec_h0))) (ec76064_1803_1_1037 I ec_h0 (ec76064_1803_1_1294 I ec_h0) ec76064_1803_1_427 (nat_lit 10) (ec76064_1803_1_1362 I ec_h0 ec76064_1803_1_57 (ec76064_1803_1_1294 I ec_h0) (ec76064_1803_1_1297 I ec_h0) (ec76064_1803_1_1371 I ec_h0))) (ec76064_1803_1_1431 I ec_h0 B hB h))) (ec76064_1803_1_1327 I ec_h0 ec76064_1803_1_731 Bool.true (nat_lit 9) (ec76064_1803_1_1324 I ec_h0 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec76064_1803_1_1294 I ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec76064_1803_1_1292 I ec_h0) ec76064_1803_1_168) ec76064_1803_1_490 ec76064_1803_1_581 (ec76064_1803_1_1396 I ec_h0 (ec76064_1803_1_1294 I ec_h0) ec76064_1803_1_403 (nat_lit 65536) (ec76064_1803_1_1382 I ec_h0 ec76064_1803_1_57 (ec76064_1803_1_1294 I ec_h0) (ec76064_1803_1_1297 I ec_h0) (ec76064_1803_1_1371 I ec_h0))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec76064_1803_1_1280 I ec_h0) (ec76064_1803_1_1292 I ec_h0) ec76064_1803_1_168 ec76064_1803_1_361 ec76064_1803_1_354 (ec76064_1803_1_1362 I ec_h0 ec76064_1803_1_23 (ec76064_1803_1_1292 I ec_h0) ec76064_1803_1_328 (ec76064_1803_1_1278 I ec_h0)) (ec76064_1803_1_1387 I ec_h0 (nat_lit 1048576) (ec76064_1803_1_1337 I ec_h0))) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec76064_1803_1_1292 I ec_h0)).2.1 ((ec76064_1803_1_648 I ec_h0).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec76064_1803_1_595 ec76064_1803_1_1207)))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec76064_1803_1_1381 I ec_h0) ec76064_1803_1_237 Bool.true (nat_lit 49990631418) (ec76064_1803_1_1344 I ec_h0 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec76064_1803_1_95 (nat_lit 0) ec76064_1803_1_116 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec76064_1803_1_1381 I ec_h0)) (ec76064_1803_1_1319 I ec_h0) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)))))

omit [Fintype I] in
theorem ec76064_1803_1_1434 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (B : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) B → @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast (@Fintype.card.{0} I ec_h0)) B → Not (@LE.le.{0} Real Real.instLE (ec76064_1803_1_813 I ec_h0) (ec76064_1803_1_542 B)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec76064_1803_1_1311 I ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false B) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (B : Real) (hB : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) B) (hi : @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast (@Fintype.card.{0} I ec_h0)) B) (h : Not (@LE.le.{0} Real Real.instLE (ec76064_1803_1_813 I ec_h0) (ec76064_1803_1_542 B))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec76064_1803_1_1311 I ec_h0) B hi (ec76064_1803_1_1433 I ec_h0 B hB h)

omit [Fintype I] in
theorem ec76064_1803_1_1435 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (B : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) B → @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast (@Fintype.card.{0} I ec_h0)) B → Not (@LE.le.{0} Real Real.instLE (ec76064_1803_1_813 I ec_h0) (ec76064_1803_1_542 B)) → @LT.lt.{0} Real Real.instLT ec76064_1803_1_193 (ec76064_1803_1_525 B) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (B : Real) (hB : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) B) (hi : @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast (@Fintype.card.{0} I ec_h0)) B) (h : Not (@LE.le.{0} Real Real.instLE (ec76064_1803_1_813 I ec_h0) (ec76064_1803_1_542 B))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec76064_1803_1_525 B) ec76064_1803_1_193 (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec76064_1803_1_525 B) ec76064_1803_1_193) (ec76064_1803_1_550 B) ec76064_1803_1_688 (ec76064_1803_1_48 (nat_lit 64) (ec76064_1803_1_525 B) ec76064_1803_1_95 (ec76064_1803_1_1372 B hB)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 143040) ec76064_1803_1_242 (ec76064_1803_1_962 B) (Nat.add ec76064_1803_1_810 ec76064_1803_1_812) ec76064_1803_1_688 (ec76064_1803_1_550 B) (Nat.add ec76064_1803_1_457 ec76064_1803_1_519) (ec76064_1803_1_295 ec76064_1803_1_138) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec76064_1803_1_993 B) ec76064_1803_1_188 ec76064_1803_1_574 ec76064_1803_1_457 ec76064_1803_1_519 (ec76064_1803_1_990 B ec76064_1803_1_40 ec76064_1803_1_188 ec76064_1803_1_347 (ec76064_1803_1_1177 B)) (ec76064_1803_1_994 B ec76064_1803_1_562 ec76064_1803_1_479 (nat_lit 64) (ec76064_1803_1_990 B ec76064_1803_1_60 ec76064_1803_1_562 ec76064_1803_1_594 (ec76064_1803_1_1149 B)))) (ec76064_1803_1_992 B ec76064_1803_1_138 (ec76064_1803_1_550 B) ec76064_1803_1_805 (ec76064_1803_1_989 B)) (nat_lit 249) (@Eq.refl.{1} Bool Bool.true) (ec76064_1803_1_997 B ec76064_1803_1_810 ec76064_1803_1_812 Bool.true Bool.true (ec76064_1803_1_997 B ec76064_1803_1_529 ec76064_1803_1_704 Bool.false Bool.true (ec76064_1803_1_995 B ec76064_1803_1_465 Bool.false (nat_lit 249) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec76064_1803_1_993 B) ec76064_1803_1_188 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec76064_1803_1_398 (nat_lit 0) (ec76064_1803_1_992 B ec76064_1803_1_40 ec76064_1803_1_188 ec76064_1803_1_347 (ec76064_1803_1_1177 B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec76064_1803_1_993 B)) ec76064_1803_1_387)) (ec76064_1803_1_995 B ec76064_1803_1_677 Bool.true (nat_lit 1599) (ec76064_1803_1_998 B ec76064_1803_1_573 ec76064_1803_1_187 ec76064_1803_1_523 ec76064_1803_1_426 (ec76064_1803_1_996 B ec76064_1803_1_562 ec76064_1803_1_496 (nat_lit 10) (ec76064_1803_1_992 B ec76064_1803_1_60 ec76064_1803_1_562 ec76064_1803_1_594 (ec76064_1803_1_1149 B))) (ec76064_1803_1_994 B ec76064_1803_1_95 ec76064_1803_1_325 (nat_lit 7) (ec76064_1803_1_1191 B)) ec76064_1803_1_1203))) (ec76064_1803_1_997 B ec76064_1803_1_718 ec76064_1803_1_500 Bool.true Bool.true (ec76064_1803_1_995 B ec76064_1803_1_700 Bool.true (nat_lit 9) (ec76064_1803_1_998 B ec76064_1803_1_200 (ec76064_1803_1_570 B) ec76064_1803_1_429 ec76064_1803_1_534 (ec76064_1803_1_996 B ec76064_1803_1_95 ec76064_1803_1_367 (nat_lit 1926) (ec76064_1803_1_992 B (nat_lit 1) ec76064_1803_1_95 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 143040)) (ec76064_1803_1_1186 B))) (ec76064_1803_1_994 B (ec76064_1803_1_550 B) ec76064_1803_1_524 (nat_lit 25) (ec76064_1803_1_990 B ec76064_1803_1_138 (ec76064_1803_1_550 B) ec76064_1803_1_805 (ec76064_1803_1_989 B))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 34416) ec76064_1803_1_133 (ec76064_1803_1_771 B) (Nat.add ec76064_1803_1_665 ec76064_1803_1_662) ec76064_1803_1_200 (ec76064_1803_1_570 B) (Nat.mul (nat_lit 1926) ec76064_1803_1_246) (Nat.mul (nat_lit 25) ec76064_1803_1_321) (ec76064_1803_1_848 B ec76064_1803_1_95 ec76064_1803_1_246 (nat_lit 1926) (ec76064_1803_1_818 B (nat_lit 1) ec76064_1803_1_95 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 34416)) (ec76064_1803_1_1137 B))) (ec76064_1803_1_842 B (ec76064_1803_1_550 B) ec76064_1803_1_321 (nat_lit 25) (ec76064_1803_1_822 B ec76064_1803_1_37 (ec76064_1803_1_550 B) ec76064_1803_1_318 (ec76064_1803_1_1097 B))) (nat_lit 3) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec76064_1803_1_835 B) ec76064_1803_1_665 ec76064_1803_1_662 Bool.true Bool.false (ec76064_1803_1_838 B ec76064_1803_1_635 Bool.true (nat_lit 7) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec76064_1803_1_835 B) ec76064_1803_1_167 (ec76064_1803_1_70 B) ec76064_1803_1_333 ec76064_1803_1_471 (ec76064_1803_1_842 B ec76064_1803_1_95 ec76064_1803_1_261 (nat_lit 963) (ec76064_1803_1_822 B (nat_lit 1) ec76064_1803_1_95 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 34416)) (ec76064_1803_1_1137 B))) (ec76064_1803_1_848 B (ec76064_1803_1_13 B) ec76064_1803_1_412 (nat_lit 100) (ec76064_1803_1_818 B ec76064_1803_1_64 (ec76064_1803_1_13 B) (ec76064_1803_1_717 B) (ec76064_1803_1_815 B))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4652) ec76064_1803_1_128 (ec76064_1803_1_705 I ec_h0 B) (Nat.add ec76064_1803_1_607 ec76064_1803_1_639) ec76064_1803_1_167 (ec76064_1803_1_70 B) (Nat.mul (nat_lit 963) ec76064_1803_1_262) (Nat.mul (nat_lit 100) ec76064_1803_1_425) (ec76064_1803_1_1418 I ec_h0 B ec76064_1803_1_95 ec76064_1803_1_262 (nat_lit 963) (ec76064_1803_1_1425 I ec_h0 B (nat_lit 1) ec76064_1803_1_95 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4652)) (ec76064_1803_1_1411 I ec_h0 B))) (ec76064_1803_1_1414 I ec_h0 B (ec76064_1803_1_13 B) ec76064_1803_1_425 (nat_lit 100) (ec76064_1803_1_1406 I ec_h0 B ec76064_1803_1_81 (ec76064_1803_1_13 B) (ec76064_1803_1_1333 I ec_h0) (ec76064_1803_1_1408 I ec_h0 B))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec76064_1803_1_1409 I ec_h0 B) ec76064_1803_1_607 ec76064_1803_1_639 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec76064_1803_1_1409 I ec_h0 B) ec76064_1803_1_167 (ec76064_1803_1_1395 I ec_h0) ec76064_1803_1_352 ec76064_1803_1_431 (ec76064_1803_1_1414 I ec_h0 B ec76064_1803_1_95 ec76064_1803_1_264 (nat_lit 963) (ec76064_1803_1_1406 I ec_h0 B (nat_lit 1) ec76064_1803_1_95 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4652)) (ec76064_1803_1_1411 I ec_h0 B))) (ec76064_1803_1_1418 I ec_h0 B (ec76064_1803_1_1296 I ec_h0) ec76064_1803_1_375 (nat_lit 100) (ec76064_1803_1_1425 I ec_h0 B ec76064_1803_1_10 (ec76064_1803_1_1296 I ec_h0) ec76064_1803_1_311 (ec76064_1803_1_1428 I ec_h0 B))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 58920) ec76064_1803_1_233 (ec76064_1803_1_1017 I ec_h0) (Nat.add ec76064_1803_1_720 ec76064_1803_1_968) ec76064_1803_1_167 (ec76064_1803_1_1395 I ec_h0) (Nat.mul (nat_lit 963) ec76064_1803_1_351) (Nat.mul (nat_lit 100) ec76064_1803_1_475) (ec76064_1803_1_1072 I ec_h0 (nat_lit 963) (ec76064_1803_1_1197 I ec_h0)) (ec76064_1803_1_1391 I ec_h0 (ec76064_1803_1_1296 I ec_h0) ec76064_1803_1_475 (nat_lit 100) (ec76064_1803_1_1329 I ec_h0 ec76064_1803_1_50 (ec76064_1803_1_1296 I ec_h0) (ec76064_1803_1_1321 I ec_h0) (ec76064_1803_1_1289 I ec_h0))) (nat_lit 9) (@Eq.refl.{1} Bool Bool.true) (ec76064_1803_1_1269 I ec_h0 (ec76064_1803_1_1062 I ec_h0 ec76064_1803_1_689 ec76064_1803_1_796 Bool.true Bool.false (ec76064_1803_1_1317 I ec_h0 ec76064_1803_1_647 Bool.true (nat_lit 9) (ec76064_1803_1_1061 I ec_h0 ec76064_1803_1_164 (ec76064_1803_1_1368 I ec_h0) ec76064_1803_1_436 ec76064_1803_1_492 (ec76064_1803_1_1391 I ec_h0 ec76064_1803_1_95 ec76064_1803_1_306 (nat_lit 1173) (ec76064_1803_1_1329 I ec_h0 (nat_lit 1) ec76064_1803_1_95 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 58920)) (ec76064_1803_1_1196 I ec_h0))) (ec76064_1803_1_1063 I ec_h0 (ec76064_1803_1_1374 I ec_h0) ec76064_1803_1_415 (nat_lit 100) (ec76064_1803_1_1335 I ec_h0 ec76064_1803_1_14 (ec76064_1803_1_1374 I ec_h0) ec76064_1803_1_342 (ec76064_1803_1_1388 I ec_h0))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12292) ec76064_1803_1_269 (ec76064_1803_1_1011 I ec_h0) (Nat.add ec76064_1803_1_530 ec76064_1803_1_986) ec76064_1803_1_164 (ec76064_1803_1_1368 I ec_h0) (Nat.mul (nat_lit 1173) ec76064_1803_1_369) (Nat.mul (nat_lit 100) ec76064_1803_1_483) (ec76064_1803_1_1331 I ec_h0 ec76064_1803_1_95 ec76064_1803_1_369 (nat_lit 1173) (ec76064_1803_1_1288 I ec_h0 (nat_lit 1) ec76064_1803_1_95 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12292)) (ec76064_1803_1_1398 I ec_h0))) (ec76064_1803_1_1390 I ec_h0 (ec76064_1803_1_1374 I ec_h0) ec76064_1803_1_483 (nat_lit 100) (ec76064_1803_1_1349 I ec_h0 ec76064_1803_1_62 (ec76064_1803_1_1374 I ec_h0) ec76064_1803_1_593 (ec76064_1803_1_1302 I ec_h0))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec76064_1803_1_1323 I ec_h0 ec76064_1803_1_530 ec76064_1803_1_986 Bool.false Bool.true (ec76064_1803_1_1355 I ec_h0 ec76064_1803_1_497 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec76064_1803_1_1312 I ec_h0) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec76064_1803_1_188 (nat_lit 0) ec76064_1803_1_446 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec76064_1803_1_1312 I ec_h0)) (ec76064_1803_1_1288 I ec_h0 ec76064_1803_1_20 ec76064_1803_1_188 ec76064_1803_1_327 (ec76064_1803_1_1306 I ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec76064_1803_1_188 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false)))) (ec76064_1803_1_1323 I ec_h0 ec76064_1803_1_715 ec76064_1803_1_807 Bool.true Bool.true (ec76064_1803_1_1355 I ec_h0 ec76064_1803_1_696 Bool.true (nat_lit 16) (ec76064_1803_1_1303 I ec_h0 ec76064_1803_1_190 ec76064_1803_1_575 ec76064_1803_1_452 ec76064_1803_1_540 (ec76064_1803_1_1390 I ec_h0 ec76064_1803_1_95 ec76064_1803_1_372 (nat_lit 69) (ec76064_1803_1_1349 I ec_h0 (nat_lit 1) ec76064_1803_1_95 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12292)) (ec76064_1803_1_1398 I ec_h0))) (ec76064_1803_1_1331 I ec_h0 ec76064_1803_1_562 ec76064_1803_1_511 (nat_lit 100) (ec76064_1803_1_1288 I ec_h0 ec76064_1803_1_140 ec76064_1803_1_562 (ec76064_1803_1_1305 I ec_h0) (ec76064_1803_1_1377 I ec_h0))) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1)) (ec76064_1803_1_1355 I ec_h0 ec76064_1803_1_788 Bool.true (nat_lit 99) (ec76064_1803_1_1303 I ec_h0 (ec76064_1803_1_234 ec76064_1803_1_577) (ec76064_1803_1_1374 I ec_h0) ec76064_1803_1_690 ec76064_1803_1_495 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec76064_1803_1_1312 I ec_h0) ec76064_1803_1_188 ec76064_1803_1_577 ec76064_1803_1_416 ec76064_1803_1_536 (ec76064_1803_1_1349 I ec_h0 ec76064_1803_1_20 ec76064_1803_1_188 ec76064_1803_1_327 (ec76064_1803_1_1306 I ec_h0)) (ec76064_1803_1_1390 I ec_h0 ec76064_1803_1_562 ec76064_1803_1_507 (nat_lit 17) (ec76064_1803_1_1349 I ec_h0 ec76064_1803_1_140 ec76064_1803_1_562 (ec76064_1803_1_1305 I ec_h0) (ec76064_1803_1_1377 I ec_h0)))) (ec76064_1803_1_1288 I ec_h0 ec76064_1803_1_62 (ec76064_1803_1_1374 I ec_h0) ec76064_1803_1_593 (ec76064_1803_1_1302 I ec_h0)) (ec76064_1803_1_46 (nat_lit 17) (nat_lit 0) ec76064_1803_1_95 (ec76064_1803_1_1275 I ec_h0) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule (ec76064_1803_1_141 (ec76064_1803_1_824 I ec_h0) (ec76064_1803_1_568 ec76064_1803_1_390) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 131072) ec76064_1803_1_95) (ec76064_1803_1_1275 I ec_h0) (Nat.mul (nat_lit 131072) ec76064_1803_1_126) ec76064_1803_1_215 (ec76064_1803_1_1336 I ec_h0 ec76064_1803_1_95 ec76064_1803_1_126 (nat_lit 131072) (ec76064_1803_1_1358 I ec_h0)) (ec76064_1803_1_1360 I ec_h0 ec76064_1803_1_41 (ec76064_1803_1_1275 I ec_h0) ec76064_1803_1_353 (ec76064_1803_1_1376 I ec_h0)) (nat_lit 9) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec76064_1803_1_1332 I ec_h0) ec76064_1803_1_554 ec76064_1803_1_390 Bool.true Bool.true (ec76064_1803_1_1282 I ec_h0 ec76064_1803_1_166 (ec76064_1803_1_1299 I ec_h0) ec76064_1803_1_244 ec76064_1803_1_298 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec76064_1803_1_1332 I ec_h0) ec76064_1803_1_95 ec76064_1803_1_127 (nat_lit 1525753) (ec76064_1803_1_1360 I ec_h0 (nat_lit 1) ec76064_1803_1_95 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 6103052)) (ec76064_1803_1_1111 I ec_h0))) (ec76064_1803_1_1336 I ec_h0 (ec76064_1803_1_1275 I ec_h0) ec76064_1803_1_236 (nat_lit 10) (ec76064_1803_1_911 I ec_h0 ec76064_1803_1_41 (ec76064_1803_1_1275 I ec_h0) ec76064_1803_1_353 (ec76064_1803_1_1376 I ec_h0))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 6103092) ec76064_1803_1_156 (ec76064_1803_1_1015 I ec_h0) (Nat.add ec76064_1803_1_654 ec76064_1803_1_615) ec76064_1803_1_166 (ec76064_1803_1_1299 I ec_h0) (Nat.mul (nat_lit 1525753) ec76064_1803_1_315) (Nat.mul (nat_lit 10) ec76064_1803_1_231) (ec76064_1803_1_1339 I ec_h0 ec76064_1803_1_95 ec76064_1803_1_315 (nat_lit 1525753) (ec76064_1803_1_1361 I ec_h0 ec76064_1803_1_21 ec76064_1803_1_95 (ec76064_1803_1_1346 I ec_h0) (ec76064_1803_1_1326 I ec_h0))) (ec76064_1803_1_1293 I ec_h0 (ec76064_1803_1_1275 I ec_h0) ec76064_1803_1_231 (nat_lit 10) (ec76064_1803_1_1347 I ec_h0 (nat_lit 1) (ec76064_1803_1_1275 I ec_h0) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 6103092)) (ec76064_1803_1_1367 I ec_h0))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec76064_1803_1_1281 I ec_h0) ec76064_1803_1_654 ec76064_1803_1_615 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec76064_1803_1_1281 I ec_h0) ec76064_1803_1_166 (ec76064_1803_1_1352 I ec_h0) ec76064_1803_1_450 ec76064_1803_1_494 (ec76064_1803_1_1293 I ec_h0 ec76064_1803_1_95 ec76064_1803_1_349 (nat_lit 1525753) (ec76064_1803_1_1347 I ec_h0 ec76064_1803_1_21 ec76064_1803_1_95 (ec76064_1803_1_1346 I ec_h0) (ec76064_1803_1_1326 I ec_h0))) (ec76064_1803_1_1339 I ec_h0 (ec76064_1803_1_1294 I ec_h0) ec76064_1803_1_411 (nat_lit 10) (ec76064_1803_1_1361 I ec_h0 ec76064_1803_1_63 (ec76064_1803_1_1294 I ec_h0) (ec76064_1803_1_1378 I ec_h0) (ec76064_1803_1_1341 I ec_h0))) (ec76064_1803_1_1431 I ec_h0 B hB h)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec76064_1803_1_1281 I ec_h0) ec76064_1803_1_582 Bool.false (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec76064_1803_1_1281 I ec_h0) (ec76064_1803_1_1294 I ec_h0) (ec76064_1803_1_1275 I ec_h0) ec76064_1803_1_453 ec76064_1803_1_205 (ec76064_1803_1_1347 I ec_h0 ec76064_1803_1_63 (ec76064_1803_1_1294 I ec_h0) (ec76064_1803_1_1378 I ec_h0) (ec76064_1803_1_1341 I ec_h0)) (ec76064_1803_1_1361 I ec_h0 (nat_lit 1) (ec76064_1803_1_1275 I ec_h0) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 6103092)) (ec76064_1803_1_1367 I ec_h0)) (ec76064_1803_1_1370 I ec_h0)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec76064_1803_1_1332 I ec_h0) ec76064_1803_1_226 Bool.true (nat_lit 215032) (ec76064_1803_1_1282 I ec_h0 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec76064_1803_1_95 (nat_lit 0) ec76064_1803_1_126 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec76064_1803_1_1332 I ec_h0)) (ec76064_1803_1_1358 I ec_h0) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)))))))))))) (ec76064_1803_1_1317 I ec_h0 ec76064_1803_1_777 Bool.false (nat_lit 999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec76064_1803_1_1351 I ec_h0) (ec76064_1803_1_1374 I ec_h0) (ec76064_1803_1_1354 I ec_h0) ec76064_1803_1_437 ec76064_1803_1_698 (ec76064_1803_1_1329 I ec_h0 ec76064_1803_1_14 (ec76064_1803_1_1374 I ec_h0) ec76064_1803_1_342 (ec76064_1803_1_1388 I ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec76064_1803_1_1351 I ec_h0) (ec76064_1803_1_1296 I ec_h0) ec76064_1803_1_636 ec76064_1803_1_498 ec76064_1803_1_517 (ec76064_1803_1_1335 I ec_h0 ec76064_1803_1_50 (ec76064_1803_1_1296 I ec_h0) (ec76064_1803_1_1321 I ec_h0) (ec76064_1803_1_1289 I ec_h0)) (ec76064_1803_1_1335 I ec_h0 ec76064_1803_1_143 ec76064_1803_1_636 (ec76064_1803_1_951 I ec_h0) (ec76064_1803_1_1054 I ec_h0))) (ec76064_1803_1_1432 I ec_h0 B hB h))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec76064_1803_1_1409 I ec_h0 B) ec76064_1803_1_612 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec76064_1803_1_1409 I ec_h0 B) (ec76064_1803_1_1296 I ec_h0) (ec76064_1803_1_13 B) ec76064_1803_1_337 ec76064_1803_1_418 (ec76064_1803_1_1406 I ec_h0 B ec76064_1803_1_10 (ec76064_1803_1_1296 I ec_h0) ec76064_1803_1_311 (ec76064_1803_1_1428 I ec_h0 B)) (ec76064_1803_1_1425 I ec_h0 B ec76064_1803_1_81 (ec76064_1803_1_13 B) (ec76064_1803_1_1333 I ec_h0) (ec76064_1803_1_1408 I ec_h0 B)) (ec76064_1803_1_1434 I ec_h0 B hB hi h))))))) (ec76064_1803_1_838 B ec76064_1803_1_623 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec76064_1803_1_835 B) (ec76064_1803_1_76 B) (ec76064_1803_1_550 B) ec76064_1803_1_489 ec76064_1803_1_341 (ec76064_1803_1_842 B (ec76064_1803_1_13 B) ec76064_1803_1_397 (nat_lit 8) (ec76064_1803_1_822 B ec76064_1803_1_64 (ec76064_1803_1_13 B) (ec76064_1803_1_717 B) (ec76064_1803_1_815 B))) (ec76064_1803_1_818 B ec76064_1803_1_37 (ec76064_1803_1_550 B) ec76064_1803_1_318 (ec76064_1803_1_1097 B)) (ec76064_1803_1_395 B))))))) (ec76064_1803_1_995 B ec76064_1803_1_408 Bool.true (nat_lit 8059) (ec76064_1803_1_998 B OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec76064_1803_1_95 (nat_lit 0) ec76064_1803_1_325 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec76064_1803_1_993 B)) (ec76064_1803_1_1191 B) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))))))

omit [Fintype I] in
theorem ec76064_1803_1_1436 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (B : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) B → @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast (@Fintype.card.{0} I ec_h0)) B → Not (@LE.le.{0} Real Real.instLE (ec76064_1803_1_813 I ec_h0) (ec76064_1803_1_542 B)) → False :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (B : Real) (hB : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) B) (hi : @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast (@Fintype.card.{0} I ec_h0)) B) (h : Not (@LE.le.{0} Real Real.instLE (ec76064_1803_1_813 I ec_h0) (ec76064_1803_1_542 B))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 76604) ec76064_1803_1_521 (ec76064_1803_1_1119 I ec_h0 B) (Nat.add ec76064_1803_1_1123 ec76064_1803_1_1156) (ec76064_1803_1_1412 I ec_h0 B ec76064_1803_1_1123 ec76064_1803_1_1156 Bool.true Bool.true (ec76064_1803_1_1236 I ec_h0 B (ec76064_1803_1_1412 I ec_h0 B ec76064_1803_1_938 ec76064_1803_1_976 Bool.false Bool.false (ec76064_1803_1_1407 I ec_h0 B ec76064_1803_1_928 Bool.false (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec76064_1803_1_1421 I ec_h0 B) (ec76064_1803_1_76 B) (ec76064_1803_1_550 B) ec76064_1803_1_712 ec76064_1803_1_678 (ec76064_1803_1_1413 I ec_h0 B (ec76064_1803_1_13 B) ec76064_1803_1_692 (nat_lit 8) (ec76064_1803_1_1426 I ec_h0 B ec76064_1803_1_493 (ec76064_1803_1_13 B) (ec76064_1803_1_1405 I ec_h0 B) (ec76064_1803_1_1420 I ec_h0 B))) (ec76064_1803_1_1422 I ec_h0 B ec76064_1803_1_402 (ec76064_1803_1_550 B) (ec76064_1803_1_1279 I ec_h0) (ec76064_1803_1_1419 I ec_h0 B)) (ec76064_1803_1_395 B))) (ec76064_1803_1_1407 I ec_h0 B ec76064_1803_1_961 Bool.false (nat_lit 174) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec76064_1803_1_1421 I ec_h0 B) (ec76064_1803_1_1374 I ec_h0) (ec76064_1803_1_1354 I ec_h0) ec76064_1803_1_576 ec76064_1803_1_872 (ec76064_1803_1_1426 I ec_h0 B ec76064_1803_1_67 (ec76064_1803_1_1374 I ec_h0) ec76064_1803_1_596 (ec76064_1803_1_1401 I ec_h0 B)) (ec76064_1803_1_1410 I ec_h0 B ec76064_1803_1_636 ec76064_1803_1_628 ec76064_1803_1_655 (ec76064_1803_1_1415 I ec_h0 B) (ec76064_1803_1_1422 I ec_h0 B ec76064_1803_1_345 ec76064_1803_1_636 (ec76064_1803_1_1058 I ec_h0) (ec76064_1803_1_1204 I ec_h0 B))) (ec76064_1803_1_1432 I ec_h0 B hB h))))) (ec76064_1803_1_1412 I ec_h0 B ec76064_1803_1_1093 ec76064_1803_1_1108 Bool.true Bool.true (ec76064_1803_1_1412 I ec_h0 B ec76064_1803_1_925 ec76064_1803_1_964 Bool.false Bool.true (ec76064_1803_1_1407 I ec_h0 B ec76064_1803_1_898 Bool.false (nat_lit 199) (ec76064_1803_1_1417 I ec_h0 B (ec76064_1803_1_1296 I ec_h0) (ec76064_1803_1_13 B) ec76064_1803_1_621 ec76064_1803_1_694 (ec76064_1803_1_1426 I ec_h0 B ec76064_1803_1_211 (ec76064_1803_1_1296 I ec_h0) (ec76064_1803_1_1012 I ec_h0) (ec76064_1803_1_1208 I ec_h0 B)) (ec76064_1803_1_1422 I ec_h0 B ec76064_1803_1_493 (ec76064_1803_1_13 B) (ec76064_1803_1_1405 I ec_h0 B) (ec76064_1803_1_1420 I ec_h0 B)) (ec76064_1803_1_1434 I ec_h0 B hB hi h))) (ec76064_1803_1_1266 I ec_h0 B)) (ec76064_1803_1_1412 I ec_h0 B ec76064_1803_1_957 ec76064_1803_1_988 Bool.true Bool.false (ec76064_1803_1_1407 I ec_h0 B ec76064_1803_1_955 Bool.true (nat_lit 174) (ec76064_1803_1_1132 I ec_h0 B (ec76064_1803_1_234 ec76064_1803_1_585) (ec76064_1803_1_1374 I ec_h0) ec76064_1803_1_791 ec76064_1803_1_571 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec76064_1803_1_1421 I ec_h0 B) ec76064_1803_1_188 ec76064_1803_1_585 ec76064_1803_1_566 ec76064_1803_1_634 (ec76064_1803_1_1426 I ec_h0 B ec76064_1803_1_2 ec76064_1803_1_188 ec76064_1803_1_360 (ec76064_1803_1_1217 I ec_h0 B)) (ec76064_1803_1_1413 I ec_h0 B ec76064_1803_1_562 ec76064_1803_1_614 (nat_lit 63) (ec76064_1803_1_1426 I ec_h0 B ec76064_1803_1_123 ec76064_1803_1_562 (ec76064_1803_1_947 I ec_h0) (ec76064_1803_1_1213 I ec_h0 B)))) (ec76064_1803_1_1422 I ec_h0 B ec76064_1803_1_67 (ec76064_1803_1_1374 I ec_h0) ec76064_1803_1_596 (ec76064_1803_1_1401 I ec_h0 B)) (ec76064_1803_1_46 (nat_lit 63) (nat_lit 0) ec76064_1803_1_95 (ec76064_1803_1_1275 I ec_h0) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 737869762948382064652) ec76064_1803_1_73 (ec76064_1803_1_836 I ec_h0) (Nat.add ec76064_1803_1_563 ec76064_1803_1_393) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 9223372036854775808) ec76064_1803_1_95) (ec76064_1803_1_1275 I ec_h0) (Nat.mul (nat_lit 9223372036854775808) ec76064_1803_1_149) (ec76064_1803_1_92 ec76064_1803_1_17) (ec76064_1803_1_1363 I ec_h0 ec76064_1803_1_95 ec76064_1803_1_149 (nat_lit 9223372036854775808) (ec76064_1803_1_1325 I ec_h0)) (ec76064_1803_1_1330 I ec_h0 ec76064_1803_1_17 (ec76064_1803_1_1275 I ec_h0) ec76064_1803_1_323 (ec76064_1803_1_1307 I ec_h0)) (nat_lit 9) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec76064_1803_1_1338 I ec_h0) ec76064_1803_1_563 ec76064_1803_1_393 Bool.true Bool.true (ec76064_1803_1_1379 I ec_h0 ec76064_1803_1_170 (ec76064_1803_1_1299 I ec_h0) ec76064_1803_1_257 ec76064_1803_1_335 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec76064_1803_1_1338 I ec_h0) ec76064_1803_1_95 ec76064_1803_1_130 (nat_lit 184467440737095516153) (ec76064_1803_1_1330 I ec_h0 (nat_lit 1) ec76064_1803_1_95 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 737869762948382064652)) (ec76064_1803_1_1109 I ec_h0))) (ec76064_1803_1_1363 I ec_h0 (ec76064_1803_1_1275 I ec_h0) ec76064_1803_1_263 (nat_lit 10) (ec76064_1803_1_909 I ec_h0 ec76064_1803_1_17 (ec76064_1803_1_1275 I ec_h0) ec76064_1803_1_323 (ec76064_1803_1_1307 I ec_h0))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 737869762948382064692) ec76064_1803_1_119 (ec76064_1803_1_1014 I ec_h0) (Nat.add ec76064_1803_1_650 ec76064_1803_1_616) ec76064_1803_1_170 (ec76064_1803_1_1299 I ec_h0) (Nat.mul (nat_lit 184467440737095516153) ec76064_1803_1_305) (Nat.mul (nat_lit 10) ec76064_1803_1_254) (ec76064_1803_1_1309 I ec_h0 ec76064_1803_1_95 ec76064_1803_1_305 (nat_lit 184467440737095516153) (ec76064_1803_1_1345 I ec_h0 ec76064_1803_1_30 ec76064_1803_1_95 (ec76064_1803_1_1286 I ec_h0) (ec76064_1803_1_1310 I ec_h0))) (ec76064_1803_1_1364 I ec_h0 (ec76064_1803_1_1275 I ec_h0) ec76064_1803_1_254 (nat_lit 10) (ec76064_1803_1_1357 I ec_h0 (nat_lit 1) (ec76064_1803_1_1275 I ec_h0) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 737869762948382064692)) (ec76064_1803_1_1291 I ec_h0))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec76064_1803_1_1290 I ec_h0) ec76064_1803_1_650 ec76064_1803_1_616 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec76064_1803_1_1290 I ec_h0) ec76064_1803_1_170 (ec76064_1803_1_1352 I ec_h0) ec76064_1803_1_404 ec76064_1803_1_468 (ec76064_1803_1_1364 I ec_h0 ec76064_1803_1_95 ec76064_1803_1_379 (nat_lit 184467440737095516153) (ec76064_1803_1_1357 I ec_h0 ec76064_1803_1_30 ec76064_1803_1_95 (ec76064_1803_1_1286 I ec_h0) (ec76064_1803_1_1310 I ec_h0))) (ec76064_1803_1_1309 I ec_h0 (ec76064_1803_1_1294 I ec_h0) ec76064_1803_1_445 (nat_lit 10) (ec76064_1803_1_1345 I ec_h0 ec76064_1803_1_75 (ec76064_1803_1_1294 I ec_h0) (ec76064_1803_1_1334 I ec_h0) (ec76064_1803_1_1369 I ec_h0))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 737869762948382064760) ec76064_1803_1_267 (ec76064_1803_1_1070 I ec_h0) (Nat.add ec76064_1803_1_684 ec76064_1803_1_963) ec76064_1803_1_170 (ec76064_1803_1_1352 I ec_h0) (Nat.mul (nat_lit 184467440737095516153) ec76064_1803_1_324) (Nat.mul (nat_lit 10) ec76064_1803_1_509) (ec76064_1803_1_1397 I ec_h0 (nat_lit 184467440737095516153) (ec76064_1803_1_1384 I ec_h0)) (ec76064_1803_1_1348 I ec_h0 (ec76064_1803_1_1294 I ec_h0) ec76064_1803_1_509 (nat_lit 10) (ec76064_1803_1_1380 I ec_h0 ec76064_1803_1_111 (ec76064_1803_1_1294 I ec_h0) (ec76064_1803_1_1365 I ec_h0) (ec76064_1803_1_1328 I ec_h0))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec76064_1803_1_1394 I ec_h0 ec76064_1803_1_684 ec76064_1803_1_963 Bool.true Bool.true (ec76064_1803_1_1356 I ec_h0 ec76064_1803_1_104 ec76064_1803_1_187 ec76064_1803_1_512 ec76064_1803_1_447 (ec76064_1803_1_1348 I ec_h0 ec76064_1803_1_42 ec76064_1803_1_464 (nat_lit 10) (ec76064_1803_1_1380 I ec_h0 ec76064_1803_1_77 ec76064_1803_1_42 (ec76064_1803_1_1313 I ec_h0) (ec76064_1803_1_1314 I ec_h0))) (ec76064_1803_1_1397 I ec_h0 (nat_lit 7) (ec76064_1803_1_1384 I ec_h0)) ec76064_1803_1_1221) (ec76064_1803_1_1394 I ec_h0 ec76064_1803_1_658 ec76064_1803_1_798 Bool.true Bool.false (ec76064_1803_1_1277 I ec_h0 ec76064_1803_1_633 Bool.true (nat_lit 9) (ec76064_1803_1_1356 I ec_h0 ec76064_1803_1_193 (ec76064_1803_1_1284 I ec_h0) ec76064_1803_1_443 ec76064_1803_1_458 (ec76064_1803_1_1348 I ec_h0 ec76064_1803_1_95 ec76064_1803_1_355 (nat_lit 18446744073709551616) (ec76064_1803_1_1380 I ec_h0 (nat_lit 1) ec76064_1803_1_95 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 737869762948382064760)) (ec76064_1803_1_1199 I ec_h0))) (ec76064_1803_1_1393 I ec_h0 ec76064_1803_1_11 (ec76064_1803_1_1284 I ec_h0) ec76064_1803_1_370 (ec76064_1803_1_1318 I ec_h0)) (ec76064_1803_1_209 (ec76064_1803_1_567 B) (ec76064_1803_1_1284 I ec_h0) (ec76064_1803_1_209 (ec76064_1803_1_525 B) (ec76064_1803_1_567 B) (ec76064_1803_1_1435 I ec_h0 B hB hi h) (ec76064_1803_1_894 B)) (ec76064_1803_1_1430 I ec_h0 B h)))) (ec76064_1803_1_1277 I ec_h0 ec76064_1803_1_773 Bool.false (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec76064_1803_1_1342 I ec_h0) (ec76064_1803_1_1284 I ec_h0) (ec76064_1803_1_1273 I ec_h0) ec76064_1803_1_461 ec76064_1803_1_693 (ec76064_1803_1_1380 I ec_h0 ec76064_1803_1_11 (ec76064_1803_1_1284 I ec_h0) ec76064_1803_1_370 (ec76064_1803_1_1318 I ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec76064_1803_1_1342 I ec_h0) (ec76064_1803_1_1294 I ec_h0) ec76064_1803_1_42 ec76064_1803_1_510 ec76064_1803_1_470 (ec76064_1803_1_1393 I ec_h0 ec76064_1803_1_111 (ec76064_1803_1_1294 I ec_h0) (ec76064_1803_1_1365 I ec_h0) (ec76064_1803_1_1328 I ec_h0)) (ec76064_1803_1_1393 I ec_h0 ec76064_1803_1_77 ec76064_1803_1_42 (ec76064_1803_1_1313 I ec_h0) (ec76064_1803_1_1314 I ec_h0))) (ec76064_1803_1_1350 I ec_h0))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec76064_1803_1_1290 I ec_h0) ec76064_1803_1_580 Bool.false (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec76064_1803_1_1290 I ec_h0) (ec76064_1803_1_1294 I ec_h0) (ec76064_1803_1_1275 I ec_h0) ec76064_1803_1_449 ec76064_1803_1_253 (ec76064_1803_1_1357 I ec_h0 ec76064_1803_1_75 (ec76064_1803_1_1294 I ec_h0) (ec76064_1803_1_1334 I ec_h0) (ec76064_1803_1_1369 I ec_h0)) (ec76064_1803_1_1345 I ec_h0 (nat_lit 1) (ec76064_1803_1_1275 I ec_h0) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 737869762948382064692)) (ec76064_1803_1_1291 I ec_h0)) (ec76064_1803_1_1370 I ec_h0)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec76064_1803_1_1338 I ec_h0) ec76064_1803_1_251 Bool.true (nat_lit 92233720368547758072) (ec76064_1803_1_1379 I ec_h0 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec76064_1803_1_95 (nat_lit 0) ec76064_1803_1_149 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec76064_1803_1_1338 I ec_h0)) (ec76064_1803_1_1325 I ec_h0) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))))))) (ec76064_1803_1_1407 I ec_h0 B ec76064_1803_1_984 Bool.false (nat_lit 24) (ec76064_1803_1_1417 I ec_h0 B (ec76064_1803_1_550 B) (ec76064_1803_1_235 I ec_h0 ec76064_1803_1_584) ec76064_1803_1_676 ec76064_1803_1_837 (ec76064_1803_1_1426 I ec_h0 B ec76064_1803_1_402 (ec76064_1803_1_550 B) (ec76064_1803_1_1279 I ec_h0) (ec76064_1803_1_1419 I ec_h0 B)) (ec76064_1803_1_1410 I ec_h0 B ec76064_1803_1_584 ec76064_1803_1_628 ec76064_1803_1_630 (ec76064_1803_1_1415 I ec_h0 B) (ec76064_1803_1_1150 I ec_h0 B (nat_lit 4) (ec76064_1803_1_1216 I ec_h0 B))) (ec76064_1803_1_48 (nat_lit 4) (ec76064_1803_1_525 B) (ec76064_1803_1_1311 I ec_h0) (ec76064_1803_1_1372 B hB) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 38000292791841676369600) ec76064_1803_1_532 (ec76064_1803_1_1155 I ec_h0 B) (Nat.add ec76064_1803_1_1121 ec76064_1803_1_1173) (ec76064_1803_1_525 B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16) (ec76064_1803_1_1311 I ec_h0)) ec76064_1803_1_710 (Nat.mul (nat_lit 16) ec76064_1803_1_651) (ec76064_1803_1_1427 I ec_h0 B) (ec76064_1803_1_1416 I ec_h0 B (ec76064_1803_1_1311 I ec_h0) ec76064_1803_1_651 (nat_lit 16) (ec76064_1803_1_1402 I ec_h0 B ec76064_1803_1_272 (ec76064_1803_1_1311 I ec_h0) (ec76064_1803_1_1353 I ec_h0) (ec76064_1803_1_1424 I ec_h0 B))) (nat_lit 284) (@Eq.refl.{1} Bool Bool.true) Bool.true (ec76064_1803_1_1271 I ec_h0 B (ec76064_1803_1_1423 I ec_h0 B ec76064_1803_1_1067 ec76064_1803_1_1122 Bool.true Bool.true (ec76064_1803_1_1423 I ec_h0 B ec76064_1803_1_896 ec76064_1803_1_923 Bool.false Bool.true (ec76064_1803_1_1400 I ec_h0 B ec76064_1803_1_873 Bool.false (nat_lit 799) (ec76064_1803_1_1166 I ec_h0 B ec76064_1803_1_42 ec76064_1803_1_562 ec76064_1803_1_673 ec76064_1803_1_602 (ec76064_1803_1_1402 I ec_h0 B ec76064_1803_1_302 ec76064_1803_1_42 (ec76064_1803_1_1107 I ec_h0) (ec76064_1803_1_1214 I ec_h0 B)) (ec76064_1803_1_1403 I ec_h0 B ec76064_1803_1_74 ec76064_1803_1_562 (ec76064_1803_1_834 I ec_h0) (ec76064_1803_1_1222 I ec_h0 B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false))) (ec76064_1803_1_1400 I ec_h0 B ec76064_1803_1_897 Bool.true (nat_lit 799) (ec76064_1803_1_1404 I ec_h0 B (ec76064_1803_1_567 B) (ec76064_1803_1_1284 I ec_h0) ec76064_1803_1_702 ec76064_1803_1_622 (ec76064_1803_1_1402 I ec_h0 B ec76064_1803_1_407 (ec76064_1803_1_567 B) (ec76064_1803_1_1112 I ec_h0) (ec76064_1803_1_1210 I ec_h0 B)) (ec76064_1803_1_1403 I ec_h0 B ec76064_1803_1_122 (ec76064_1803_1_1284 I ec_h0) (ec76064_1803_1_965 I ec_h0) (ec76064_1803_1_1220 I ec_h0 B)) (ec76064_1803_1_1429 I ec_h0 B h)))) (ec76064_1803_1_1234 I ec_h0 B (ec76064_1803_1_1423 I ec_h0 B ec76064_1803_1_920 ec76064_1803_1_886 Bool.true Bool.true (ec76064_1803_1_1400 I ec_h0 B ec76064_1803_1_899 Bool.true (nat_lit 514) (ec76064_1803_1_1404 I ec_h0 B ec76064_1803_1_193 (ec76064_1803_1_525 B) ec76064_1803_1_611 ec76064_1803_1_710 (ec76064_1803_1_1416 I ec_h0 B ec76064_1803_1_95 ec76064_1803_1_588 (nat_lit 18446744073709551616) (ec76064_1803_1_1402 I ec_h0 B ec76064_1803_1_33 ec76064_1803_1_95 (ec76064_1803_1_765 I ec_h0) (ec76064_1803_1_1223 I ec_h0 B))) (ec76064_1803_1_1427 I ec_h0 B) (ec76064_1803_1_1435 I ec_h0 B hB hi h))) (ec76064_1803_1_1400 I ec_h0 B ec76064_1803_1_830 Bool.true (nat_lit 79) (ec76064_1803_1_1404 I ec_h0 B (ec76064_1803_1_1299 I ec_h0) (ec76064_1803_1_1359 I ec_h0) ec76064_1803_1_587 ec76064_1803_1_683 (ec76064_1803_1_1416 I ec_h0 B (ec76064_1803_1_1275 I ec_h0) ec76064_1803_1_561 (nat_lit 10) (ec76064_1803_1_1402 I ec_h0 B (nat_lit 1) (ec76064_1803_1_1275 I ec_h0) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 38000292791841676369600)) (ec76064_1803_1_1225 I ec_h0 B))) (ec76064_1803_1_1167 I ec_h0 B (ec76064_1803_1_1311 I ec_h0) ec76064_1803_1_652 (nat_lit 57) (ec76064_1803_1_1403 I ec_h0 B ec76064_1803_1_272 (ec76064_1803_1_1311 I ec_h0) (ec76064_1803_1_1353 I ec_h0) (ec76064_1803_1_1424 I ec_h0 B))) (OAI.NumberTheory.Transcendence.Arith.Scl.Project.posLt (ec76064_1803_1_1311 I ec_h0) ec76064_1803_1_645 ec76064_1803_1_189 (ec76064_1803_1_1299 I ec_h0) (ec76064_1803_1_1359 I ec_h0) (ec76064_1803_1_1300 I ec_h0 (nat_lit 10) ec76064_1803_1_617 (ec76064_1803_1_1275 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec76064_1803_1_1275 I ec_h0))) (ec76064_1803_1_1300 I ec_h0 (nat_lit 57) ec76064_1803_1_95 (ec76064_1803_1_1311 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec76064_1803_1_1301 I ec_h0) (ec76064_1803_1_1311 I ec_h0) (ec76064_1803_1_1301 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec76064_1803_1_1311 I ec_h0) ec76064_1803_1_95 (ec76064_1803_1_1301 I ec_h0) ec76064_1803_1_95 (ec76064_1803_1_1301 I ec_h0) (ec76064_1803_1_1285 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' ec76064_1803_1_95) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec76064_1803_1_1301 I ec_h0))) (ec76064_1803_1_1285 I ec_h0))) (ec76064_1803_1_1433 I ec_h0 B hB h) ec76064_1803_1_1226)))))))))))))) (@Eq.refl.{1} Bool Bool.true)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma moment_le (hB : 10 ≤ B) (hi : Fintype.card I ≤ B) :
    bound I ≤ exp (B ^ 8) := by
  first
    | exact
        (by rename_i ec_h0; exact (@Classical.byContradiction (@LE.le Real Real.instLE (ec76064_1803_1_813 I ec_h0) (ec76064_1803_1_542 B)) (ec76064_1803_1_1436 I ec_h0 B hB hi)))
    | exact
        (NESTED_SKIPPED)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_367 :
    Nat :=
  ec76064_2162_1_344 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_480 :
    Nat :=
  Nat.mul (nat_lit 425) ec76064_2162_1_367

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_761 :
    Nat :=
  ec76064_2162_1_40 ec76064_2162_1_721

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_937 :
    Nat :=
  Nat.add ec76064_2162_1_495 ec76064_2162_1_761

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_987 :
    Nat :=
  Nat.add ec76064_2162_1_755 ec76064_2162_1_539

omit [Fintype I] in
theorem ec76064_2162_1_1388 :
    ∀ (R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1982464) ec76064_2162_1_109 (ec76064_2162_1_571 R)) ec76064_2162_1_150 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_2162_1_109 (nat_lit 1)) :=
  fun (R : Real) ↦ ec76064_2162_1_681 R (nat_lit 1) ec76064_2162_1_150 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1982464)) (ec76064_2162_1_1212 R)

omit [Fintype I] in
theorem ec76064_2162_1_1635 :
    ∀ (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 103022656) ec76064_2162_1_204 (ec76064_2162_1_1050 R) ec76064_2162_1_139 (ec76064_2162_1_758 R) :=
  fun (R : Real) ↦ ec76064_2162_1_1198 R ec76064_2162_1_139 (ec76064_2162_1_540 R) (ec76064_2162_1_758 R) (ec76064_2162_1_1200 R)

omit [Fintype I] in
theorem ec76064_2162_1_2181 :
    ∀ (K : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K → Not (ec76064_2162_1_103 (ec76064_2162_1_785 K) ec76064_2162_1_150) → False :=
  fun (K : Real) (hK : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K) (h : Not (ec76064_2162_1_103 (ec76064_2162_1_785 K) ec76064_2162_1_150)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 9360) ec76064_2162_1_192 (ec76064_2162_1_949 K) (Nat.add ec76064_2162_1_987 ec76064_2162_1_937) (ec76064_2162_1_1119 K ec76064_2162_1_987 ec76064_2162_1_937 Bool.true Bool.true (ec76064_2162_1_2094 K hK (ec76064_2162_1_1117 K ec76064_2162_1_470 Bool.true (nat_lit 127) (ec76064_2162_1_1118 K (ec76064_2162_1_612 K) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec76064_2162_1_392 (nat_lit 0) (ec76064_2162_1_1070 K ec76064_2162_1_52 (ec76064_2162_1_612 K) ec76064_2162_1_364 (ec76064_2162_1_1580 K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec76064_2162_1_1088 K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 8) ec76064_2162_1_105 (ec76064_2162_1_1054 K) (Nat.add ec76064_2162_1_254 ec76064_2162_1_562) (ec76064_2162_1_612 K) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec76064_2162_1_147 ec76064_2162_1_7) (nat_lit 0) (ec76064_2162_1_1185 K ec76064_2162_1_7 (ec76064_2162_1_612 K) (ec76064_2162_1_730 K) (ec76064_2162_1_1181 K)) (ec76064_2162_1_1193 K) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec76064_2162_1_1179 K) ec76064_2162_1_254 ec76064_2162_1_562 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec76064_2162_1_1179 K) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec76064_2162_1_671 K) (nat_lit 0) ec76064_2162_1_177 (ec76064_2162_1_1193 K) (ec76064_2162_1_1185 K (nat_lit 1) (ec76064_2162_1_671 K) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)) (ec76064_2162_1_1629 K)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec76064_2162_1_830 K) (ec76064_2162_1_671 K) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec76064_2162_1_251 (ec76064_2162_1_830 K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec76064_2162_1_251 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.true)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.true ec76064_2162_1_150 (ec76064_2162_1_800 K) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec76064_2162_1_785 K) ec76064_2162_1_150 h) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe (ec76064_2162_1_830 K) (ec76064_2162_1_671 K) (ec76064_2162_1_1552 K)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec76064_2162_1_1179 K) (ec76064_2162_1_671 K) (ec76064_2162_1_636 K) ec76064_2162_1_208 ec76064_2162_1_319 (ec76064_2162_1_1177 K (nat_lit 1) (ec76064_2162_1_671 K) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)) (ec76064_2162_1_1629 K)) (ec76064_2162_1_1177 K ec76064_2162_1_7 (ec76064_2162_1_612 K) (ec76064_2162_1_730 K) (ec76064_2162_1_1181 K)) (ec76064_2162_1_621 K))))))) (ec76064_2162_1_1119 K ec76064_2162_1_495 ec76064_2162_1_761 Bool.true Bool.false (ec76064_2162_1_1117 K ec76064_2162_1_368 Bool.true (nat_lit 1699) (ec76064_2162_1_1118 K OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec76064_2162_1_150 (nat_lit 0) ec76064_2162_1_302 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec76064_2162_1_1088 K)) (ec76064_2162_1_1084 K (nat_lit 1) ec76064_2162_1_150 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9360)) (ec76064_2162_1_1718 K)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec76064_2162_1_1117 K ec76064_2162_1_721 Bool.false (nat_lit 127) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec76064_2162_1_1088 K) (ec76064_2162_1_136 K) (ec76064_2162_1_612 K) ec76064_2162_1_516 ec76064_2162_1_412 (ec76064_2162_1_1098 K (ec76064_2162_1_15 K) ec76064_2162_1_471 (nat_lit 4) (ec76064_2162_1_1070 K ec76064_2162_1_133 (ec76064_2162_1_15 K) (ec76064_2162_1_829 K) (ec76064_2162_1_1082 K))) (ec76064_2162_1_1084 K ec76064_2162_1_52 (ec76064_2162_1_612 K) ec76064_2162_1_364 (ec76064_2162_1_1580 K)) (ec76064_2162_1_443 K))))) (@Eq.refl.{1} Bool Bool.true)

omit [Fintype I] in
theorem ec76064_2162_1_2182 :
    ∀ (K : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K → ec76064_2162_1_103 (ec76064_2162_1_785 K) ec76064_2162_1_150 :=
  fun (K : Real) (hK : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K) ↦ @Classical.byContradiction (ec76064_2162_1_103 (ec76064_2162_1_785 K) ec76064_2162_1_150) (ec76064_2162_1_2181 K hK)

omit [Fintype I] in
theorem ec76064_2162_1_2245 :
    ∀ (K b R : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1863 K b R) (Nat.add ec76064_2162_1_842 ec76064_2162_1_1224) Bool.false :=
  fun (K b R : Real) (hK : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K) ↦ ec76064_2162_1_2230 K b R (ec76064_2162_1_1942 K hK)

omit [Fintype I] in
theorem ec76064_2162_1_2253 :
    ∀ (K b R : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1863 K b R) (Nat.mul (Nat.succ (nat_lit 767)) ec76064_2162_1_1404) Bool.false :=
  fun (K b R : Real) (hK : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K) ↦ ec76064_2162_1_1871 K b R ec76064_2162_1_1404 Bool.false (nat_lit 767) (ec76064_2162_1_2245 K b R hK)

omit [Fintype I] in
theorem ec76064_2162_1_2267 :
    ∀ (K b R : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1863 K b R) ec76064_2162_1_1627 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1863 K b R) (Nat.add ec76064_2162_1_1410 ec76064_2162_1_1627) (Bool.or Bool.false Bool.false) :=
  fun (K b R : Real) (hK : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K) ↦ ec76064_2162_1_1867 K b R ec76064_2162_1_1410 ec76064_2162_1_1627 Bool.false Bool.false (ec76064_2162_1_2253 K b R hK)

omit [Fintype I] in
theorem ec76064_2162_1_2646 :
    ∀ (K b : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) b → @LE.le.{0} Real Real.instLE b (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) → Not (ec76064_2162_1_30 (ec76064_2162_1_932 K b) (ec76064_2162_1_785 K)) → False :=
  fun (K b : Real) (hK : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K) (hb : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) b) (hb' : @LE.le.{0} Real Real.instLE b (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) (h : Not (ec76064_2162_1_30 (ec76064_2162_1_932 K b) (ec76064_2162_1_785 K))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 72) ec76064_2162_1_642 (ec76064_2162_1_1795 K b) (Nat.add ec76064_2162_1_1786 ec76064_2162_1_1791) (ec76064_2162_1_2634 K b ec76064_2162_1_1786 ec76064_2162_1_1791 Bool.true Bool.false (ec76064_2162_1_2634 K b ec76064_2162_1_1527 ec76064_2162_1_1665 Bool.true Bool.false (ec76064_2162_1_2634 K b ec76064_2162_1_1170 ec76064_2162_1_1305 Bool.true Bool.false (ec76064_2162_1_2036 K b (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.true (ec76064_2162_1_800 K) (ec76064_2162_1_2635 K b) (ec76064_2162_1_2644 K b h) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec76064_2162_1_629 K) (ec76064_2162_1_800 K) ((ec76064_2162_1_619 K).1 ((ec76064_2162_1_429 K).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec76064_2162_1_585 K ec76064_2162_1_1939 hK))) (ec76064_2162_1_1548 K)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec76064_2162_1_2640 K b) ec76064_2162_1_1291 Bool.false (nat_lit 1) (ec76064_2162_1_1809 K b (ec76064_2162_1_612 K) (ec76064_2162_1_136 K) ec76064_2162_1_807 ec76064_2162_1_863 (ec76064_2162_1_2638 K b ec76064_2162_1_448 (ec76064_2162_1_612 K) (ec76064_2162_1_1684 K b) (ec76064_2162_1_1988 K b)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec76064_2162_1_2640 K b) (ec76064_2162_1_15 K) ec76064_2162_1_839 (nat_lit 4) (ec76064_2162_1_2637 K b ec76064_2162_1_533 (ec76064_2162_1_15 K) (ec76064_2162_1_2642 K b) (ec76064_2162_1_2643 K b))) (ec76064_2162_1_443 K)))) (ec76064_2162_1_2345 K b)) (ec76064_2162_1_2206 K b (ec76064_2162_1_2634 K b ec76064_2162_1_1315 ec76064_2162_1_1564 Bool.false Bool.false (ec76064_2162_1_1810 K b (ec76064_2162_1_124 K) (ec76064_2162_1_613 K) ec76064_2162_1_861 ec76064_2162_1_873 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec76064_2162_1_2640 K b) (ec76064_2162_1_15 K) ec76064_2162_1_832 (nat_lit 8) (ec76064_2162_1_2638 K b ec76064_2162_1_533 (ec76064_2162_1_15 K) (ec76064_2162_1_2642 K b) (ec76064_2162_1_2643 K b))) (ec76064_2162_1_2637 K b ec76064_2162_1_561 (ec76064_2162_1_613 K) (ec76064_2162_1_1737 K b) (ec76064_2162_1_1943 K b)) (ec76064_2162_1_444 K)) (ec76064_2162_1_2634 K b ec76064_2162_1_1366 ec76064_2162_1_1175 Bool.false Bool.false (ec76064_2162_1_2127 K b ((ec76064_2162_1_2633 K b).2.2.2.2.1 (ec76064_2162_1_2645 K b hb h))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec76064_2162_1_2640 K b) (ec76064_2162_1_5 b) (ec76064_2162_1_612 K) ec76064_2162_1_674 ec76064_2162_1_817 (ec76064_2162_1_2638 K b (nat_lit 1) (ec76064_2162_1_5 b) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 72)) (ec76064_2162_1_2015 K b)) (ec76064_2162_1_1997 K b) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true b (ec76064_2162_1_580 K) hb' (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe b OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le b OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec76064_2162_1_2636 K b) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.skipGuard (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le b OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec76064_2162_1_803 K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec76064_2162_1_2636 K b) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec76064_2162_1_2633 K b).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec76064_2162_1_631 K) (ec76064_2162_1_803 K) (ec76064_2162_1_779 K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec76064_2162_1_803 K) (ec76064_2162_1_631 K) (ec76064_2162_1_1361 K)))) (ec76064_2162_1_2645 K b hb h))))))))) (@Eq.refl.{1} Bool Bool.true)

omit [Fintype I] in
theorem ec76064_2162_1_2647 :
    ∀ (K b : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) b → @LE.le.{0} Real Real.instLE b (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) → ec76064_2162_1_30 (ec76064_2162_1_932 K b) (ec76064_2162_1_785 K) :=
  fun (K b : Real) (hK : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K) (hb : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) b) (hb' : @LE.le.{0} Real Real.instLE b (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) ↦ @Classical.byContradiction (ec76064_2162_1_30 (ec76064_2162_1_932 K b) (ec76064_2162_1_785 K)) (ec76064_2162_1_2646 K b hK hb hb')

omit [Fintype I] in
theorem ec76064_2162_1_2648 :
    ∀ (K b : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) b → @LE.le.{0} Real Real.instLE b (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec76064_2162_1_932 K b) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76064_2162_1_932 K b)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76064_2162_1_800 K)) :=
  fun (K b : Real) (hK : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K) (hb : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) b) (hb' : @LE.le.{0} Real Real.instLE b (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true (ec76064_2162_1_932 K b) (ec76064_2162_1_800 K) (ec76064_2162_1_2647 K b hK hb hb')

omit [Fintype I] in
theorem ec76064_2162_1_2649 :
    ∀ (K b : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) b → @LE.le.{0} Real Real.instLE b (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) → @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec76064_2162_1_785 K) ec76064_2162_1_150 → @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec76064_2162_1_932 K b) ec76064_2162_1_150 :=
  fun (K b : Real) (hK : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K) (hb : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) b) (hb' : @LE.le.{0} Real Real.instLE b (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) ↦ @LE.le.trans.{0} Real Real.instPreorder (ec76064_2162_1_932 K b) (ec76064_2162_1_785 K) ec76064_2162_1_150 (ec76064_2162_1_2647 K b hK hb hb')

omit [Fintype I] in
theorem ec76064_2162_1_2657 :
    ∀ (K b : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) b → @LE.le.{0} Real Real.instLE b (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) → @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec76064_2162_1_932 K b) ec76064_2162_1_150 :=
  fun (K b : Real) (hK : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K) (hb : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) b) (hb' : @LE.le.{0} Real Real.instLE b (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) ↦ ec76064_2162_1_2649 K b hK hb hb' (ec76064_2162_1_2182 K hK)

omit [Fintype I] in
theorem ec76064_2162_1_2658 :
    ∀ (K b : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) b → @LE.le.{0} Real Real.instLE b (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) → @LE.le.{0} Real Real.instLE (@abs.{0} Real Real.lattice Real.instAddGroup (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real Real.instSub) (Real.exp (ec76064_2162_1_899 K b)) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@abs.{0} Real Real.lattice Real.instAddGroup (ec76064_2162_1_899 K b))) :=
  fun (K b : Real) (hK : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K) (hb : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) b) (hb' : @LE.le.{0} Real Real.instLE b (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) ↦ @Real.abs_exp_sub_one_le (ec76064_2162_1_899 K b) (ec76064_2162_1_2657 K b hK hb hb')

omit [Fintype I] in
theorem ec76064_2162_1_2659 :
    ∀ (K b : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) b → @LE.le.{0} Real Real.instLE b (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) → And (ec76064_2162_1_521 (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real Real.instAddCommGroup))))) (ec76064_2162_1_1256 K b)) (ec76064_2162_1_1068 K b)) (ec76064_2162_1_521 (ec76064_2162_1_1068 K b) (ec76064_2162_1_1256 K b)) :=
  fun (K b : Real) (hK : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K) (hb : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) b) (hb' : @LE.le.{0} Real Real.instLE b (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) ↦ @Iff.mp (ec76064_2162_1_521 (@abs.{0} Real ec76064_2162_1_115 (@AddCommGroup.toAddGroup.{0} Real Real.instAddCommGroup) (ec76064_2162_1_1068 K b)) (ec76064_2162_1_1256 K b)) (And (ec76064_2162_1_521 (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real Real.instAddCommGroup))))) (ec76064_2162_1_1256 K b)) (ec76064_2162_1_1068 K b)) (ec76064_2162_1_521 (ec76064_2162_1_1068 K b) (ec76064_2162_1_1256 K b))) (@abs_le.{0} Real Real.instAddCommGroup Real.linearOrder Real.instIsOrderedAddMonoid (ec76064_2162_1_1068 K b) (ec76064_2162_1_1256 K b)) (ec76064_2162_1_2658 K b hK hb hb')

omit [Fintype I] in
theorem ec76064_2162_1_2660 :
    ∀ (K b : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) b → @LE.le.{0} Real Real.instLE b (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) → ec76064_2162_1_521 (ec76064_2162_1_1068 K b) (ec76064_2162_1_1256 K b) :=
  fun (K b : Real) (hK : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K) (hb : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) b) (hb' : @LE.le.{0} Real Real.instLE b (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) ↦ @And.right (ec76064_2162_1_521 (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real Real.instAddCommGroup))))) (ec76064_2162_1_1256 K b)) (ec76064_2162_1_1068 K b)) (ec76064_2162_1_521 (ec76064_2162_1_1068 K b) (ec76064_2162_1_1256 K b)) (ec76064_2162_1_2659 K b hK hb hb')

omit [Fintype I] in
theorem ec76064_2162_1_2661 :
    ∀ (K b R : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) b → @LE.le.{0} Real Real.instLE b (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) → @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) R → @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) R (ec76064_2162_1_1068 K b)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) R (ec76064_2162_1_1256 K b)) :=
  fun (K b R : Real) (hK : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K) (hb : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) b) (hb' : @LE.le.{0} Real Real.instLE b (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) ↦ @mul_le_mul_of_nonneg_left.{0} Real Real.instMul Real.instZero Real.instPreorder R (ec76064_2162_1_1068 K b) (ec76064_2162_1_1256 K b) ec76064_2162_1_121 (ec76064_2162_1_2660 K b hK hb hb')

omit [Fintype I] in
theorem ec76064_2162_1_2662 :
    ∀ (K b R : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) b → @LE.le.{0} Real Real.instLE b (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) R → @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) R (ec76064_2162_1_1068 K b)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) R (ec76064_2162_1_1256 K b)) :=
  fun (K b R : Real) (hK : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K) (hb : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) b) (hb' : @LE.le.{0} Real Real.instLE b (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) (hR : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) R) ↦ ec76064_2162_1_2661 K b R hK hb hb' hR

omit [Fintype I] in
theorem ec76064_2162_1_2663 :
    ∀ (K b R : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) b → @LE.le.{0} Real Real.instLE b (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) R → ec76064_2162_1_30 (ec76064_2162_1_1164 K b R) (ec76064_2162_1_1312 K b R) :=
  fun (K b R : Real) (hK : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K) (hb : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) b) (hb' : @LE.le.{0} Real Real.instLE b (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) (hR : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) R) ↦ @ec76064_2162_1_92 (@Eq.{1} Real) ec76064_2162_1_30 ec76064_2162_1_30 (@instTransEq.{0, 1, 1} Real Real ec76064_2162_1_30) (ec76064_2162_1_1164 K b R) (ec76064_2162_1_1213 K b R) (ec76064_2162_1_1312 K b R) (@Eq.mpr.{0} (ec76064_2162_1_1183 K b R (ec76064_2162_1_1213 K b R)) (ec76064_2162_1_1183 K b R (ec76064_2162_1_1423 K b R)) (@id.{0} (@Eq.{1} Prop (ec76064_2162_1_1183 K b R (ec76064_2162_1_1213 K b R)) (ec76064_2162_1_1183 K b R (ec76064_2162_1_1423 K b R))) (@ec76064_2162_1_11 (ec76064_2162_1_606 R (ec76064_2162_1_641 (ec76064_2162_1_915 K b) ec76064_2162_1_150)) (ec76064_2162_1_1423 K b R) (fun (_a : Real) ↦ ec76064_2162_1_1183 K b R _a) (@mul_sub.{0} Real ec76064_2162_1_183 R (ec76064_2162_1_915 K b) ec76064_2162_1_150))) (@Eq.mpr.{0} (ec76064_2162_1_1183 K b R (ec76064_2162_1_1423 K b R)) (ec76064_2162_1_1183 K b R (ec76064_2162_1_1331 K b R R)) (@id.{0} (@Eq.{1} Prop (ec76064_2162_1_1183 K b R (ec76064_2162_1_1423 K b R)) (ec76064_2162_1_1183 K b R (ec76064_2162_1_1331 K b R R))) (@ec76064_2162_1_11 (@ec76064_2162_1_86 (@instHMul.{0} Real (@MulOne.toMul.{0} Real ec76064_2162_1_194)) R (@ec76064_2162_1_63 (@One.toOfNat1.{0} Real (@MulOne.toOne.{0} Real ec76064_2162_1_194)))) R (fun (_a : Real) ↦ ec76064_2162_1_1183 K b R (ec76064_2162_1_1331 K b R _a)) (@mul_one.{0} Real ec76064_2162_1_129 R))) (@Eq.refl.{1} Real (ec76064_2162_1_1164 K b R)))) (ec76064_2162_1_2662 K b R hK hb hb' hR)

omit [Fintype I] in
theorem ec76064_2162_1_2664 :
    ∀ (K b R : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) b → @LE.le.{0} Real Real.instLE b (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) R → ec76064_2162_1_30 (ec76064_2162_1_1312 K b R) ec76064_2162_1_802 → ec76064_2162_1_103 (ec76064_2162_1_1164 K b R) ec76064_2162_1_802 :=
  fun (K b R : Real) (hK : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K) (hb : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) b) (hb' : @LE.le.{0} Real Real.instLE b (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) (hR : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) R) ↦ @ec76064_2162_1_92 ec76064_2162_1_30 ec76064_2162_1_30 ec76064_2162_1_103 (@instTransLE.{0} Real Real.instPreorder) (ec76064_2162_1_1164 K b R) (ec76064_2162_1_1312 K b R) ec76064_2162_1_802 (ec76064_2162_1_2663 K b R hK hb hb' hR)

omit [Fintype I] in
theorem ec76064_2162_1_2717 :
    ∀ (K b R : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) b → @LE.le.{0} Real Real.instLE b (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) R → @LE.le.{0} Real Real.instLE R K → Not (ec76064_2162_1_30 (ec76064_2162_1_1312 K b R) ec76064_2162_1_802) → False :=
  fun (K b R : Real) (hK : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K) (hb : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) b) (hb' : @LE.le.{0} Real Real.instLE b (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) (hR : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) R) (hR' : @LE.le.{0} Real Real.instLE R K) (h : Not (ec76064_2162_1_30 (ec76064_2162_1_1312 K b R) ec76064_2162_1_802)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 41904) ec76064_2162_1_790 (ec76064_2162_1_1859 K b R) (Nat.add ec76064_2162_1_1886 ec76064_2162_1_1941) (ec76064_2162_1_2703 K b R ec76064_2162_1_1886 ec76064_2162_1_1941 Bool.true Bool.false (ec76064_2162_1_2703 K b R ec76064_2162_1_1778 ec76064_2162_1_1821 Bool.true Bool.false (ec76064_2162_1_2703 K b R ec76064_2162_1_1535 ec76064_2162_1_1647 Bool.true Bool.false (ec76064_2162_1_2703 K b R ec76064_2162_1_1395 ec76064_2162_1_890 Bool.true Bool.true (ec76064_2162_1_2711 K b R ec76064_2162_1_1391 Bool.true (nat_lit 255) (ec76064_2162_1_2293 K b R (ec76064_2162_1_844 (ec76064_2162_1_2706 K b R) (ec76064_2162_1_2714 K b R h) ec76064_2162_1_1973))) (ec76064_2162_1_2231 K b R)) (ec76064_2162_1_2559 K b R)) (ec76064_2162_1_2598 K b R)) (ec76064_2162_1_2656 K b R (ec76064_2162_1_2703 K b R ec76064_2162_1_1739 ec76064_2162_1_1801 Bool.false Bool.false (ec76064_2162_1_2267 K b R hK (ec76064_2162_1_2711 K b R ec76064_2162_1_1623 Bool.false (nat_lit 255) (ec76064_2162_1_2339 K b R ((ec76064_2162_1_2710 K b R).2.2.2.2.1 (ec76064_2162_1_2715 K b R h))))) (ec76064_2162_1_2703 K b R ec76064_2162_1_1469 ec76064_2162_1_1738 Bool.false Bool.false (ec76064_2162_1_2711 K b R ec76064_2162_1_1463 Bool.false (nat_lit 255) (ec76064_2162_1_2051 K b R (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true R K hR' (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe R OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le R OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec76064_2162_1_2706 K b R) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.skipGuard (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le R OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec76064_2162_1_2695 K b)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec76064_2162_1_2706 K b R) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec76064_2162_1_2710 K b R).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 12) ec76064_2162_1_125 (ec76064_2162_1_1474 K b) (Nat.add ec76064_2162_1_494 ec76064_2162_1_587) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec76064_2162_1_2695 K b) (nat_lit 0) ec76064_2162_1_181 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec76064_2162_1_2692 K b)) (ec76064_2162_1_2699 K b (nat_lit 1) (ec76064_2162_1_2695 K b) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec76064_2162_1_2701 K b)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec76064_2162_1_2692 K b) ec76064_2162_1_494 ec76064_2162_1_587 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec76064_2162_1_2692 K b) ec76064_2162_1_360 Bool.false (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec76064_2162_1_2692 K b) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec76064_2162_1_2694 K b) (nat_lit 0) ec76064_2162_1_312 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec76064_2162_1_2692 K b)) (ec76064_2162_1_2700 K b ec76064_2162_1_29 (ec76064_2162_1_2694 K b) (ec76064_2162_1_2697 K b) (ec76064_2162_1_2693 K b)) (ec76064_2162_1_920 K b).1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec76064_2162_1_2692 K b) (ec76064_2162_1_2696 K b) (ec76064_2162_1_2695 K b) ec76064_2162_1_406 ec76064_2162_1_169 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec76064_2162_1_2692 K b) (ec76064_2162_1_2694 K b) ec76064_2162_1_313 (nat_lit 2) (ec76064_2162_1_2699 K b ec76064_2162_1_29 (ec76064_2162_1_2694 K b) (ec76064_2162_1_2697 K b) (ec76064_2162_1_2693 K b))) (ec76064_2162_1_2700 K b (nat_lit 1) (ec76064_2162_1_2695 K b) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec76064_2162_1_2701 K b)) (ec76064_2162_1_2698 K b))))) (ec76064_2162_1_2715 K b R h)))))) (ec76064_2162_1_2703 K b R ec76064_2162_1_1385 ec76064_2162_1_1637 Bool.false Bool.false (ec76064_2162_1_2711 K b R ec76064_2162_1_1376 Bool.false (nat_lit 255) (ec76064_2162_1_2322 K b R (ec76064_2162_1_2648 K b hK hb hb' (ec76064_2162_1_2716 K b R hR h)))) (ec76064_2162_1_2711 K b R ec76064_2162_1_1631 Bool.false (nat_lit 255) (ec76064_2162_1_2280 K b R ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.true (ec76064_2162_1_2695 K b) (ec76064_2162_1_2694 K b) Bool.false (nat_lit 2) (nat_lit 1) (ec76064_2162_1_1253 K b) (@Eq.refl.{1} Bool Bool.true)).1 (ec76064_2162_1_2716 K b R hR h))))))))) (@Eq.refl.{1} Bool Bool.true)

omit [Fintype I] in
theorem ec76064_2162_1_2718 :
    ∀ (K b R : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) b → @LE.le.{0} Real Real.instLE b (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) R → @LE.le.{0} Real Real.instLE R K → ec76064_2162_1_30 (ec76064_2162_1_1312 K b R) ec76064_2162_1_802 :=
  fun (K b R : Real) (hK : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K) (hb : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) b) (hb' : @LE.le.{0} Real Real.instLE b (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) (hR : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) R) (hR' : @LE.le.{0} Real Real.instLE R K) ↦ @Classical.byContradiction (ec76064_2162_1_30 (ec76064_2162_1_1312 K b R) ec76064_2162_1_802) (ec76064_2162_1_2717 K b R hK hb hb' hR hR')

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_70 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_4235_1_60

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_85 :
    Nat :=
  ec76064_4235_1_70 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_107 :
    Nat :=
  Nat.mul (nat_lit 10) ec76064_4235_1_85

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_197 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_4235_1_186

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_198 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_4235_1_186

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_201 :
    Nat :=
  ec76064_4235_1_198 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_205 :
    Nat :=
  ec76064_4235_1_197 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_208 :
    Nat :=
  ec76064_4235_1_197 ec76064_4235_1_0

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_210 :
    Nat :=
  ec76064_4235_1_198 ec76064_4235_1_0

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_220 :
    Nat :=
  ec76064_4235_1_197 ec76064_4235_1_51

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_228 :
    Nat :=
  ec76064_4235_1_198 ec76064_4235_1_51

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_229 :
    Nat :=
  ec76064_4235_1_198 ec76064_4235_1_77

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_235 :
    Nat :=
  ec76064_4235_1_197 ec76064_4235_1_77

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_241 :
    Nat :=
  ec76064_4235_1_197 ec76064_4235_1_100

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_250 :
    Nat :=
  ec76064_4235_1_198 ec76064_4235_1_100

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_253 :
    Nat :=
  ec76064_4235_1_198 ec76064_4235_1_110

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_258 :
    Nat :=
  ec76064_4235_1_197 ec76064_4235_1_110

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_269 :
    Nat :=
  ec76064_4235_1_197 ec76064_4235_1_125

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_272 :
    Nat :=
  ec76064_4235_1_198 ec76064_4235_1_125

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_281 :
    Nat :=
  ec76064_4235_1_197 ec76064_4235_1_133

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_283 :
    Nat :=
  ec76064_4235_1_198 ec76064_4235_1_133

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_290 :
    Nat :=
  ec76064_4235_1_197 ec76064_4235_1_139

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_295 :
    Nat :=
  ec76064_4235_1_198 ec76064_4235_1_139

omit [Fintype I] in
theorem ec76064_4235_1_296 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec76064_4235_1_60 ec76064_4235_1_257 ec76064_4235_1_60 ec76064_4235_1_257 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 44) ec76064_4235_1_60 ec76064_4235_1_257

omit [Fintype I] in
theorem ec76064_4235_1_299 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec76064_4235_1_60 ec76064_4235_1_257 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec76064_4235_1_60 ec76064_4235_1_257) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_4235_1_60 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 44) ec76064_4235_1_60 ec76064_4235_1_257

omit [Fintype I] in
theorem ec76064_4235_1_300 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec76064_4235_1_60 ec76064_4235_1_257 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec76064_4235_1_60 ec76064_4235_1_257) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_4235_1_60 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 44) ec76064_4235_1_60 ec76064_4235_1_257

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_304 :
    Nat :=
  ec76064_4235_1_197 ec76064_4235_1_160

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_305 :
    Nat :=
  ec76064_4235_1_198 ec76064_4235_1_160

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_309 :
    Nat :=
  Nat.mul (nat_lit 2) ec76064_4235_1_304

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_310 :
    Nat :=
  ec76064_4235_1_197 ec76064_4235_1_181

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_315 :
    Nat :=
  Nat.mul (nat_lit 4) ec76064_4235_1_305

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_317 :
    Nat :=
  ec76064_4235_1_198 ec76064_4235_1_181

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_331 :
    Nat :=
  Nat.add ec76064_4235_1_205 ec76064_4235_1_208

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_342 :
    Nat :=
  Nat.add ec76064_4235_1_220 ec76064_4235_1_235

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_344 :
    Nat :=
  Nat.add ec76064_4235_1_210 ec76064_4235_1_250

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_357 :
    Nat :=
  Nat.add ec76064_4235_1_253 ec76064_4235_1_241

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_359 :
    Nat :=
  Nat.add ec76064_4235_1_228 ec76064_4235_1_290

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_362 :
    Nat :=
  Nat.add ec76064_4235_1_229 ec76064_4235_1_290

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_364 :
    Nat :=
  Nat.add ec76064_4235_1_269 ec76064_4235_1_258

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_385 :
    Nat :=
  Nat.add ec76064_4235_1_272 ec76064_4235_1_309

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_389 :
    Nat :=
  Nat.add ec76064_4235_1_315 ec76064_4235_1_281

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_391 :
    Nat :=
  Nat.add ec76064_4235_1_295 ec76064_4235_1_304

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_392 :
    Nat :=
  Nat.add ec76064_4235_1_283 ec76064_4235_1_310

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_395 :
    Nat :=
  Nat.add ec76064_4235_1_201 ec76064_4235_1_342

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_397 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1)) ec76064_4235_1_391

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_411 :
    Nat :=
  Nat.add ec76064_4235_1_317 ec76064_4235_1_331

omit [Fintype I] in
theorem ec76064_4235_1_423 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec76064_4235_1_60 ec76064_4235_1_257 ec76064_4235_1_23 ec76064_4235_1_114 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 44) ec76064_4235_1_60 ec76064_4235_1_257 ec76064_4235_1_23 ec76064_4235_1_149 ec76064_4235_1_114 ec76064_4235_1_296

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_430 :
    Nat :=
  Nat.add ec76064_4235_1_357 ec76064_4235_1_364

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_434 :
    Nat :=
  Nat.add ec76064_4235_1_362 ec76064_4235_1_392

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_441 :
    Nat :=
  Nat.add ec76064_4235_1_397 ec76064_4235_1_389

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_448 :
    Nat :=
  Nat.add ec76064_4235_1_411 ec76064_4235_1_395

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_452 :
    Nat :=
  Nat.add ec76064_4235_1_344 ec76064_4235_1_430

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_456 :
    Nat :=
  Nat.add ec76064_4235_1_359 ec76064_4235_1_434

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_469 :
    Nat :=
  Nat.add ec76064_4235_1_385 ec76064_4235_1_448

omit [Fintype I] in
theorem ec76064_4235_1_491 :
    ∀ (B K x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_4235_1_482 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_4235_1_482 B K) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_4235_1_482 B K) (Nat.add k l) Bool.false :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec76064_4235_1_482 B K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_510 :
    Nat :=
  Nat.add ec76064_4235_1_441 ec76064_4235_1_452

omit [Fintype I] in
theorem ec76064_4235_1_511 :
    ∀ (L : Nat) (B H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 60) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 60) ec76064_4235_1_186 (ec76064_4235_1_508 L B H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 60) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 60) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 60) ec76064_4235_1_186 (ec76064_4235_1_508 L B H K) d t :=
  fun (L : Nat) (B H K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 60) ec76064_4235_1_186 (ec76064_4235_1_508 L B H K)

omit [Fintype I] in
theorem ec76064_4235_1_513 :
    ∀ (L : Nat) (B H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 60) ec76064_4235_1_186 (ec76064_4235_1_508 L B H K) ec76064_4235_1_186 (ec76064_4235_1_508 L B H K) :=
  fun (L : Nat) (B H K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 60) ec76064_4235_1_186 (ec76064_4235_1_508 L B H K)

omit [Fintype I] in
theorem ec76064_4235_1_514 :
    ∀ (L : Nat) (B H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 60) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 60) ec76064_4235_1_186 (ec76064_4235_1_508 L B H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 60) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 60) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 60) ec76064_4235_1_186 (ec76064_4235_1_508 L B H K)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_4235_1_186 d) :=
  fun (L : Nat) (B H K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 60) ec76064_4235_1_186 (ec76064_4235_1_508 L B H K)

omit [Fintype I] in
theorem ec76064_4235_1_515 :
    ∀ (L : Nat) (B H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 60) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 60) ec76064_4235_1_186 (ec76064_4235_1_508 L B H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 60) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 60) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 60) ec76064_4235_1_186 (ec76064_4235_1_508 L B H K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_4235_1_186 d) :=
  fun (L : Nat) (B H K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 60) ec76064_4235_1_186 (ec76064_4235_1_508 L B H K)

omit [Fintype I] in
theorem ec76064_4235_1_516 :
    ∀ (L : Nat) (B H K x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_4235_1_512 L B H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_4235_1_512 L B H K) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_4235_1_512 L B H K) (Nat.add k l) Bool.false :=
  fun (L : Nat) (B H K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec76064_4235_1_512 L B H K)

omit [Fintype I] in
theorem ec76064_4235_1_517 :
    ∀ (L : Nat) (B H K x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_4235_1_512 L B H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_4235_1_512 L B H K) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_4235_1_512 L B H K) (Nat.add k l) Bool.false :=
  fun (L : Nat) (B H K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec76064_4235_1_512 L B H K)

omit [Fintype I] in
theorem ec76064_4235_1_518 :
    ∀ (L : Nat) (B H K x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_4235_1_512 L B H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_4235_1_512 L B H K) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_4235_1_512 L B H K) (Nat.add k l) Bool.false :=
  fun (L : Nat) (B H K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec76064_4235_1_512 L B H K)

omit [Fintype I] in
theorem ec76064_4235_1_519 :
    ∀ (L : Nat) (B H K : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_4235_1_512 L B H K) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_4235_1_512 L B H K) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_4235_1_512 L B H K) (Nat.add k l) (Bool.or s t) :=
  fun (L : Nat) (B H K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec76064_4235_1_512 L B H K)

omit [Fintype I] in
theorem ec76064_4235_1_520 :
    ∀ (L : Nat) (B H K x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_4235_1_512 L B H K) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_4235_1_512 L B H K) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_4235_1_512 L B H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (L : Nat) (B H K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec76064_4235_1_512 L B H K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_523 :
    Nat :=
  Nat.add ec76064_4235_1_469 ec76064_4235_1_456

omit [Fintype I] in
theorem ec76064_4235_1_530 :
    ∀ (L : Nat) (B H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 60) ec76064_4235_1_186 (ec76064_4235_1_508 L B H K) ec76064_4235_1_181 (ec76064_4235_1_480 L B H K) :=
  fun (L : Nat) (B H K : Real) ↦ ec76064_4235_1_511 L B H K ec76064_4235_1_181 (ec76064_4235_1_335 L H K) (ec76064_4235_1_480 L B H K) (ec76064_4235_1_513 L B H K)

omit [Fintype I] in
theorem ec76064_4235_1_535 :
    ∀ (L : Nat) (B H K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 60) ec76064_4235_1_186 (ec76064_4235_1_508 L B H K)) (ec76064_4235_1_11 K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_4235_1_186 ec76064_4235_1_160) :=
  fun (L : Nat) (B H K : Real) ↦ ec76064_4235_1_514 L B H K ec76064_4235_1_160 (ec76064_4235_1_11 K) (ec76064_4235_1_467 L B H K) (ec76064_4235_1_530 L B H K)

omit [Fintype I] in
theorem ec76064_4235_1_536 :
    ∀ (L : Nat) (B H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 60) ec76064_4235_1_186 (ec76064_4235_1_508 L B H K) ec76064_4235_1_160 (ec76064_4235_1_467 L B H K) :=
  fun (L : Nat) (B H K : Real) ↦ ec76064_4235_1_511 L B H K ec76064_4235_1_160 (ec76064_4235_1_11 K) (ec76064_4235_1_467 L B H K) (ec76064_4235_1_530 L B H K)

omit [Fintype I] in
theorem ec76064_4235_1_541 :
    ∀ (L : Nat) (B H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 60) ec76064_4235_1_186 (ec76064_4235_1_508 L B H K) ec76064_4235_1_139 (ec76064_4235_1_460 L H K) :=
  fun (L : Nat) (B H K : Real) ↦ ec76064_4235_1_511 L B H K ec76064_4235_1_139 (ec76064_4235_1_3 B) (ec76064_4235_1_460 L H K) (ec76064_4235_1_536 L B H K)

omit [Fintype I] in
theorem ec76064_4235_1_542 :
    ∀ (L : Nat) (B H K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 60) ec76064_4235_1_186 (ec76064_4235_1_508 L B H K)) (ec76064_4235_1_3 B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_4235_1_186 ec76064_4235_1_139) :=
  fun (L : Nat) (B H K : Real) ↦ ec76064_4235_1_514 L B H K ec76064_4235_1_139 (ec76064_4235_1_3 B) (ec76064_4235_1_460 L H K) (ec76064_4235_1_536 L B H K)

omit [Fintype I] in
theorem ec76064_4235_1_549 :
    ∀ (L : Nat) (B H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 60) ec76064_4235_1_186 (ec76064_4235_1_508 L B H K) ec76064_4235_1_133 (ec76064_4235_1_453 L H K) :=
  fun (L : Nat) (B H K : Real) ↦ ec76064_4235_1_511 L B H K ec76064_4235_1_133 (ec76064_4235_1_166 K) (ec76064_4235_1_453 L H K) (ec76064_4235_1_541 L B H K)

omit [Fintype I] in
theorem ec76064_4235_1_555 :
    ∀ (L : Nat) (B H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 60) ec76064_4235_1_186 (ec76064_4235_1_508 L B H K) ec76064_4235_1_125 (ec76064_4235_1_440 L H K) :=
  fun (L : Nat) (B H K : Real) ↦ ec76064_4235_1_511 L B H K ec76064_4235_1_125 (ec76064_4235_1_165 K) (ec76064_4235_1_440 L H K) (ec76064_4235_1_549 L B H K)

omit [Fintype I] in
theorem ec76064_4235_1_559 :
    ∀ (L : Nat) (B H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 60) ec76064_4235_1_186 (ec76064_4235_1_508 L B H K) ec76064_4235_1_110 (ec76064_4235_1_426 L H K) :=
  fun (L : Nat) (B H K : Real) ↦ ec76064_4235_1_511 L B H K ec76064_4235_1_110 (ec76064_4235_1_185 K) (ec76064_4235_1_426 L H K) (ec76064_4235_1_555 L B H K)

omit [Fintype I] in
theorem ec76064_4235_1_566 :
    ∀ (L : Nat) (B H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 60) ec76064_4235_1_186 (ec76064_4235_1_508 L B H K) ec76064_4235_1_100 (ec76064_4235_1_396 L H K) :=
  fun (L : Nat) (B H K : Real) ↦ ec76064_4235_1_511 L B H K ec76064_4235_1_100 (ec76064_4235_1_265 K) (ec76064_4235_1_396 L H K) (ec76064_4235_1_559 L B H K)

omit [Fintype I] in
theorem ec76064_4235_1_568 :
    ∀ (L : Nat) (B H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 60) ec76064_4235_1_186 (ec76064_4235_1_508 L B H K) ec76064_4235_1_77 (ec76064_4235_1_367 L H K) :=
  fun (L : Nat) (B H K : Real) ↦ ec76064_4235_1_511 L B H K ec76064_4235_1_77 (ec76064_4235_1_14 H) (ec76064_4235_1_367 L H K) (ec76064_4235_1_566 L B H K)

omit [Fintype I] in
theorem ec76064_4235_1_570 :
    ∀ (L : Nat) (B H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 60) ec76064_4235_1_186 (ec76064_4235_1_508 L B H K) ec76064_4235_1_51 (ec76064_4235_1_345 L H K) :=
  fun (L : Nat) (B H K : Real) ↦ ec76064_4235_1_511 L B H K ec76064_4235_1_51 (ec76064_4235_1_69 L) (ec76064_4235_1_345 L H K) (ec76064_4235_1_568 L B H K)

omit [Fintype I] in
theorem ec76064_4235_1_572 :
    ∀ (L : Nat) (B H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 60) ec76064_4235_1_186 (ec76064_4235_1_508 L B H K) ec76064_4235_1_0 (ec76064_4235_1_157 L H) :=
  fun (L : Nat) (B H K : Real) ↦ ec76064_4235_1_511 L B H K ec76064_4235_1_0 (ec76064_4235_1_277 K) (ec76064_4235_1_157 L H) (ec76064_4235_1_570 L B H K)

omit [Fintype I] in
theorem ec76064_4235_1_580 :
    ∀ (L : Nat) (B H K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_4235_1_512 L B H K) ec76064_4235_1_364 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_4235_1_512 L B H K) (Nat.add ec76064_4235_1_357 ec76064_4235_1_364) (Bool.or Bool.false Bool.false) :=
  fun (L : Nat) (B H K : Real) ↦ ec76064_4235_1_519 L B H K ec76064_4235_1_357 ec76064_4235_1_364 Bool.false Bool.false (ec76064_4235_1_516 L B H K (ec76064_4235_1_185 K) (ec76064_4235_1_265 K) ec76064_4235_1_253 ec76064_4235_1_241 (ec76064_4235_1_515 L B H K ec76064_4235_1_110 (ec76064_4235_1_185 K) (ec76064_4235_1_426 L H K) (ec76064_4235_1_555 L B H K)) (ec76064_4235_1_514 L B H K ec76064_4235_1_100 (ec76064_4235_1_265 K) (ec76064_4235_1_396 L H K) (ec76064_4235_1_559 L B H K)) (ec76064_4235_1_431 K))

omit [Fintype I] in
theorem ec76064_4235_1_590 :
    ∀ (L : Nat) (B H K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_4235_1_512 L B H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec76064_4235_1_69 L) (ec76064_4235_1_14 H)) (Nat.add ec76064_4235_1_220 ec76064_4235_1_235) :=
  fun (L : Nat) (B H K : Real) ↦ ec76064_4235_1_520 L B H K (ec76064_4235_1_69 L) (ec76064_4235_1_14 H) ec76064_4235_1_220 ec76064_4235_1_235 (ec76064_4235_1_514 L B H K ec76064_4235_1_51 (ec76064_4235_1_69 L) (ec76064_4235_1_345 L H K) (ec76064_4235_1_568 L B H K)) (ec76064_4235_1_514 L B H K ec76064_4235_1_77 (ec76064_4235_1_14 H) (ec76064_4235_1_367 L H K) (ec76064_4235_1_566 L B H K))

omit [Fintype I] in
theorem ec76064_4235_1_592 :
    ∀ (L : Nat) (B H K : Real), @Eq.{1} Real (ec76064_4235_1_277 K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec76064_4235_1_265 K)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_4235_1_512 L B H K) (Nat.add ec76064_4235_1_210 ec76064_4235_1_250) Bool.false :=
  fun (L : Nat) (B H K : Real) ↦ ec76064_4235_1_517 L B H K (ec76064_4235_1_277 K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec76064_4235_1_265 K)) ec76064_4235_1_210 ec76064_4235_1_250 (ec76064_4235_1_515 L B H K ec76064_4235_1_0 (ec76064_4235_1_277 K) (ec76064_4235_1_157 L H) (ec76064_4235_1_570 L B H K)) (ec76064_4235_1_515 L B H K ec76064_4235_1_100 (ec76064_4235_1_265 K) (ec76064_4235_1_396 L H K) (ec76064_4235_1_559 L B H K))

omit [Fintype I] in
theorem ec76064_4235_1_594 :
    ∀ (L : Nat) (B H K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_4235_1_512 L B H K) (Nat.add ec76064_4235_1_210 ec76064_4235_1_250) Bool.false :=
  fun (L : Nat) (B H K : Real) ↦ ec76064_4235_1_592 L B H K (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.true (ec76064_4235_1_246 K)).1

omit [Fintype I] in
theorem ec76064_4235_1_596 :
    ∀ (L : Nat) (B H K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_4235_1_512 L B H K) ec76064_4235_1_430 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_4235_1_512 L B H K) (Nat.add ec76064_4235_1_344 ec76064_4235_1_430) (Bool.or Bool.false Bool.false) :=
  fun (L : Nat) (B H K : Real) ↦ ec76064_4235_1_519 L B H K ec76064_4235_1_344 ec76064_4235_1_430 Bool.false Bool.false (ec76064_4235_1_594 L B H K)

omit [Fintype I] in
theorem ec76064_4235_1_601 :
    ∀ (L : Nat) (B H K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_4235_1_512 L B H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec76064_4235_1_129 L H) (ec76064_4235_1_277 K)) (Nat.add ec76064_4235_1_205 ec76064_4235_1_208) :=
  fun (L : Nat) (B H K : Real) ↦ ec76064_4235_1_520 L B H K (ec76064_4235_1_129 L H) (ec76064_4235_1_277 K) ec76064_4235_1_205 ec76064_4235_1_208 (ec76064_4235_1_514 L B H K (nat_lit 1) (ec76064_4235_1_129 L H) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 60)) (ec76064_4235_1_572 L B H K)) (ec76064_4235_1_514 L B H K ec76064_4235_1_0 (ec76064_4235_1_277 K) (ec76064_4235_1_157 L H) (ec76064_4235_1_570 L B H K))

omit [Fintype I] in
theorem ec76064_4235_1_604 :
    ∀ (L : Nat) (B H K : Real), @Eq.{1} Real (ec76064_4235_1_335 L H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec76064_4235_1_129 L H) (ec76064_4235_1_277 K)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_4235_1_512 L B H K) (Nat.add ec76064_4235_1_317 ec76064_4235_1_331) Bool.false :=
  fun (L : Nat) (B H K : Real) ↦ ec76064_4235_1_517 L B H K (ec76064_4235_1_335 L H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec76064_4235_1_129 L H) (ec76064_4235_1_277 K)) ec76064_4235_1_317 ec76064_4235_1_331 (ec76064_4235_1_515 L B H K ec76064_4235_1_181 (ec76064_4235_1_335 L H K) (ec76064_4235_1_480 L B H K) (ec76064_4235_1_513 L B H K)) (ec76064_4235_1_601 L B H K)

omit [Fintype I] in
theorem ec76064_4235_1_614 :
    ∀ (L : Nat) (B H K : Real), @Eq.{1} Real (ec76064_4235_1_129 L H) (ec76064_4235_1_75 L (ec76064_4235_1_14 H)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_4235_1_512 L B H K) (Nat.add ec76064_4235_1_201 ec76064_4235_1_342) Bool.false :=
  fun (L : Nat) (B H K : Real) ↦ ec76064_4235_1_517 L B H K (ec76064_4235_1_129 L H) (ec76064_4235_1_75 L (ec76064_4235_1_14 H)) ec76064_4235_1_201 ec76064_4235_1_342 (ec76064_4235_1_515 L B H K (nat_lit 1) (ec76064_4235_1_129 L H) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 60)) (ec76064_4235_1_572 L B H K)) (ec76064_4235_1_590 L B H K)

omit [Fintype I] in
theorem ec76064_4235_1_615 :
    ∀ (L : Nat) (B H K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_4235_1_512 L B H K) (Nat.add ec76064_4235_1_357 ec76064_4235_1_364) (Bool.or Bool.false Bool.false) :=
  fun (L : Nat) (B H K : Real) ↦ ec76064_4235_1_580 L B H K (ec76064_4235_1_516 L B H K (ec76064_4235_1_178 K) (ec76064_4235_1_185 K) ec76064_4235_1_269 ec76064_4235_1_258 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec76064_4235_1_512 L B H K) (ec76064_4235_1_165 K) ec76064_4235_1_269 (ec76064_4235_1_514 L B H K ec76064_4235_1_125 (ec76064_4235_1_165 K) (ec76064_4235_1_440 L H K) (ec76064_4235_1_549 L B H K))) (ec76064_4235_1_514 L B H K ec76064_4235_1_110 (ec76064_4235_1_185 K) (ec76064_4235_1_426 L H K) (ec76064_4235_1_555 L B H K)) (ec76064_4235_1_170 K))

omit [Fintype I] in
theorem ec76064_4235_1_627 :
    ∀ (L : Nat) (B H K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_4235_1_512 L B H K) (Nat.add ec76064_4235_1_344 ec76064_4235_1_430) (Bool.or Bool.false Bool.false) :=
  fun (L : Nat) (B H K : Real) ↦ ec76064_4235_1_596 L B H K (ec76064_4235_1_615 L B H K)

omit [Fintype I] in
theorem ec76064_4235_1_670 :
    ∀ (L : Nat) (B H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 60) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 60) ec76064_4235_1_186 (ec76064_4235_1_508 L B H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 60) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 60) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 60) ec76064_4235_1_186 (ec76064_4235_1_508 L B H K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_4235_1_186 d) :=
  fun (L : Nat) (B H K : Real) ↦ ec76064_4235_1_515 L B H K

omit [Fintype I] in
theorem ec76064_4235_1_671 :
    ∀ (L : Nat) (B H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 60) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 60) ec76064_4235_1_186 (ec76064_4235_1_508 L B H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 60) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 60) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 60) ec76064_4235_1_186 (ec76064_4235_1_508 L B H K)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_4235_1_186 d) :=
  fun (L : Nat) (B H K : Real) ↦ ec76064_4235_1_514 L B H K

omit [Fintype I] in
theorem ec76064_4235_1_672 :
    ∀ (L : Nat) (B H K x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_4235_1_512 L B H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_4235_1_512 L B H K) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_4235_1_512 L B H K) (Nat.add k l) Bool.false :=
  fun (L : Nat) (B H K : Real) ↦ ec76064_4235_1_518 L B H K

omit [Fintype I] in
theorem ec76064_4235_1_673 :
    ∀ (L : Nat) (B H K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 60) ec76064_4235_1_186 (ec76064_4235_1_508 L B H K)) (ec76064_4235_1_3 B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_4235_1_186 ec76064_4235_1_139) :=
  fun (L : Nat) (B H K : Real) ↦ ec76064_4235_1_542 L B H K

omit [Fintype I] in
theorem ec76064_4235_1_675 :
    ∀ (L : Nat) (B H K : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_4235_1_512 L B H K) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_4235_1_512 L B H K) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_4235_1_512 L B H K) (Nat.add k l) (Bool.or s t) :=
  fun (L : Nat) (B H K : Real) ↦ ec76064_4235_1_519 L B H K

omit [Fintype I] in
theorem ec76064_4235_1_676 :
    ∀ (L : Nat) (B H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 60) ec76064_4235_1_186 (ec76064_4235_1_508 L B H K) ec76064_4235_1_139 (ec76064_4235_1_460 L H K) :=
  fun (L : Nat) (B H K : Real) ↦ ec76064_4235_1_541 L B H K

omit [Fintype I] in
theorem ec76064_4235_1_677 :
    ∀ (L : Nat) (B H K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 60) ec76064_4235_1_186 (ec76064_4235_1_508 L B H K)) (ec76064_4235_1_11 K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_4235_1_186 ec76064_4235_1_160) :=
  fun (L : Nat) (B H K : Real) ↦ ec76064_4235_1_535 L B H K

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_ChartCertificate
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Rational chart polynomial with explicit thresholds

The bounds on the degrees and numbers of chart generators combine
with the explicit threshold on Witt length to produce a polynomial
admitting representatives on all charts.
-/

namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Charts

open OAI.NumberTheory.Vojta.Geometry.Jacobian Count Transition
open MvPolynomial Filter Real

@[reducible] noncomputable def ec70422_944_1_24 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_944_1_15

@[reducible] noncomputable def ec70422_944_1_25 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_944_1_16

@[reducible] noncomputable def ec70422_944_1_26 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_944_1_16

@[reducible] noncomputable def ec70422_944_1_30 :
    Nat :=
  ec70422_944_1_25 (nat_lit 1)

@[reducible] noncomputable def ec70422_944_1_33 :
    Nat :=
  ec70422_944_1_26 (nat_lit 1)

@[reducible] noncomputable def ec70422_944_1_34 :
    Nat :=
  ec70422_944_1_24 (nat_lit 1)

@[reducible] noncomputable def ec70422_944_1_44 :
    Nat :=
  ec70422_944_1_26 ec70422_944_1_8

@[reducible] noncomputable def ec70422_944_1_45 :
    Nat :=
  Nat.mul (nat_lit 70) ec70422_944_1_33

@[reducible] noncomputable def ec70422_944_1_47 :
    Nat :=
  ec70422_944_1_25 ec70422_944_1_8

@[reducible] noncomputable def ec70422_944_1_52 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_944_1_42

@[reducible] noncomputable def ec70422_944_1_53 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_944_1_51

@[reducible] noncomputable def ec70422_944_1_54 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_944_1_51

@[reducible] noncomputable def ec70422_944_1_55 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_944_1_42

@[reducible] noncomputable def ec70422_944_1_57 :
    Nat :=
  ec70422_944_1_52 (nat_lit 1)

@[reducible] noncomputable def ec70422_944_1_59 :
    Nat :=
  ec70422_944_1_53 (nat_lit 1)

@[reducible] noncomputable def ec70422_944_1_61 :
    Nat :=
  Nat.mul (nat_lit 100) ec70422_944_1_47

@[reducible] noncomputable def ec70422_944_1_62 :
    Nat :=
  ec70422_944_1_54 (nat_lit 1)

@[reducible] noncomputable def ec70422_944_1_65 :
    Nat :=
  ec70422_944_1_55 ec70422_944_1_9

@[reducible] noncomputable def ec70422_944_1_66 :
    Nat :=
  ec70422_944_1_52 ec70422_944_1_9

@[reducible] noncomputable def ec70422_944_1_67 :
    Nat :=
  ec70422_944_1_53 ec70422_944_1_4

@[reducible] noncomputable def ec70422_944_1_69 :
    Nat :=
  Nat.add (nat_lit 0) ec70422_944_1_66

@[reducible] noncomputable def ec70422_944_1_70 :
    Nat :=
  Nat.mul (nat_lit 10) ec70422_944_1_65

@[reducible] noncomputable def ec70422_944_1_71 :
    Nat :=
  ec70422_944_1_54 ec70422_944_1_17

@[reducible] noncomputable def ec70422_944_1_72 :
    Nat :=
  ec70422_944_1_55 ec70422_944_1_14

@[reducible] noncomputable def ec70422_944_1_73 :
    Nat :=
  ec70422_944_1_52 ec70422_944_1_14

@[reducible] noncomputable def ec70422_944_1_74 :
    Nat :=
  ec70422_944_1_53 ec70422_944_1_17

@[reducible] noncomputable def ec70422_944_1_75 :
    Nat :=
  Nat.mul (nat_lit 7) ec70422_944_1_66

@[reducible] noncomputable def ec70422_944_1_77 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_944_1_76

@[reducible] noncomputable def ec70422_944_1_78 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_944_1_76

@[reducible] noncomputable def ec70422_944_1_79 :
    Nat :=
  ec70422_944_1_55 ec70422_944_1_32

@[reducible] noncomputable def ec70422_944_1_80 :
    Nat :=
  ec70422_944_1_77 (nat_lit 1)

@[reducible] noncomputable def ec70422_944_1_81 :
    Nat :=
  ec70422_944_1_54 ec70422_944_1_29

@[reducible] noncomputable def ec70422_944_1_82 :
    Nat :=
  ec70422_944_1_78 (nat_lit 1)

@[reducible] noncomputable def ec70422_944_1_83 :
    Nat :=
  Nat.add ec70422_944_1_72 (nat_lit 0)

@[reducible] noncomputable def ec70422_944_1_84 :
    Nat :=
  ec70422_944_1_52 ec70422_944_1_32

@[reducible] noncomputable def ec70422_944_1_85 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1)) ec70422_944_1_69

@[reducible] noncomputable def ec70422_944_1_87 :
    Nat :=
  ec70422_944_1_78 ec70422_944_1_3

@[reducible] noncomputable def ec70422_944_1_88 :
    Nat :=
  Nat.mul (nat_lit 10) ec70422_944_1_79

@[reducible] noncomputable def ec70422_944_1_90 :
    Nat :=
  ec70422_944_1_77 ec70422_944_1_3

@[reducible] noncomputable def ec70422_944_1_92 :
    Nat :=
  Nat.mul (nat_lit 65536) ec70422_944_1_82

@[reducible] noncomputable def ec70422_944_1_94 :
    Nat :=
  Nat.mul (nat_lit 14) ec70422_944_1_84

@[reducible] noncomputable def ec70422_944_1_98 :
    Nat :=
  ec70422_944_1_6 ec70422_944_1_83

@[reducible] noncomputable def ec70422_944_1_100 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec70422_944_1_90

@[reducible] noncomputable def ec70422_944_1_101 :
    Nat :=
  ec70422_944_1_78 ec70422_944_1_19

@[reducible] noncomputable def ec70422_944_1_102 :
    Nat :=
  Nat.add (nat_lit 0) ec70422_944_1_90

@[reducible] noncomputable def ec70422_944_1_103 :
    Nat :=
  ec70422_944_1_77 ec70422_944_1_19

@[reducible] noncomputable def ec70422_944_1_104 :
    Nat :=
  Nat.mul (nat_lit 16384) ec70422_944_1_87

@[reducible] noncomputable def ec70422_944_1_108 :
    Nat :=
  ec70422_944_1_78 ec70422_944_1_31

@[reducible] noncomputable def ec70422_944_1_109 :
    Nat :=
  ec70422_944_1_77 ec70422_944_1_31

@[reducible] noncomputable def ec70422_944_1_111 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1030791086079)) ec70422_944_1_102

@[reducible] noncomputable def ec70422_944_1_112 :
    Nat :=
  ec70422_944_1_78 ec70422_944_1_41

@[reducible] noncomputable def ec70422_944_1_113 :
    Nat :=
  ec70422_944_1_77 ec70422_944_1_41

@[reducible] noncomputable def ec70422_944_1_114 :
    Nat :=
  Nat.add ec70422_944_1_67 ec70422_944_1_62

@[reducible] noncomputable def ec70422_944_1_115 :
    Nat :=
  ec70422_944_1_77 ec70422_944_1_58

@[reducible] noncomputable def ec70422_944_1_116 :
    Nat :=
  Nat.add ec70422_944_1_70 ec70422_944_1_57

@[reducible] noncomputable def ec70422_944_1_117 :
    Nat :=
  ec70422_944_1_78 ec70422_944_1_58

@[reducible] noncomputable def ec70422_944_1_118 :
    Nat :=
  Nat.add ec70422_944_1_59 ec70422_944_1_71

@[reducible] noncomputable def ec70422_944_1_120 :
    Nat :=
  ec70422_944_1_78 ec70422_944_1_68

@[reducible] noncomputable def ec70422_944_1_121 :
    Nat :=
  ec70422_944_1_77 ec70422_944_1_68

@[reducible] noncomputable def ec70422_944_1_122 :
    Nat :=
  ec70422_944_1_6 ec70422_944_1_116

@[reducible] noncomputable def ec70422_944_1_124 :
    Nat :=
  Nat.mul (nat_lit 64) ec70422_944_1_121

@[reducible] noncomputable def ec70422_944_1_125 :
    Nat :=
  Nat.mul (nat_lit 65536) ec70422_944_1_120

@[reducible] noncomputable def ec70422_944_1_127 :
    Nat :=
  Nat.add ec70422_944_1_74 ec70422_944_1_81

@[reducible] noncomputable def ec70422_944_1_130 :
    Nat :=
  Nat.add ec70422_944_1_88 ec70422_944_1_75

@[reducible] noncomputable def ec70422_944_1_132 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 13)) ec70422_944_1_130

@[reducible] noncomputable def ec70422_944_1_133 :
    Nat :=
  Nat.add ec70422_944_1_101 ec70422_944_1_80

theorem ec70422_944_1_134 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec70422_944_1_15 ec70422_944_1_129 ec70422_944_1_15 ec70422_944_1_129 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 44) ec70422_944_1_15 ec70422_944_1_129

theorem ec70422_944_1_135 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec70422_944_1_15 ec70422_944_1_129 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec70422_944_1_15 ec70422_944_1_129) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_944_1_15 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 44) ec70422_944_1_15 ec70422_944_1_129

@[reducible] noncomputable def ec70422_944_1_138 :
    Nat :=
  ec70422_944_1_0 ec70422_944_1_133

theorem ec70422_944_1_139 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec70422_944_1_15 ec70422_944_1_129 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec70422_944_1_15 ec70422_944_1_129) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_944_1_15 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 44) ec70422_944_1_15 ec70422_944_1_129

@[reducible] noncomputable def ec70422_944_1_140 :
    Nat :=
  Nat.add ec70422_944_1_103 ec70422_944_1_100

theorem ec70422_944_1_141 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec70422_944_1_16 ec70422_944_1_131 ec70422_944_1_16 ec70422_944_1_131 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 680) ec70422_944_1_16 ec70422_944_1_131

theorem ec70422_944_1_142 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec70422_944_1_16 ec70422_944_1_131 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec70422_944_1_16 ec70422_944_1_131) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_944_1_16 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 680) ec70422_944_1_16 ec70422_944_1_131

theorem ec70422_944_1_144 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec70422_944_1_16 ec70422_944_1_131 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec70422_944_1_16 ec70422_944_1_131) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_944_1_16 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 680) ec70422_944_1_16 ec70422_944_1_131

theorem ec70422_944_1_145 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70422_944_1_143 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70422_944_1_143 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec70422_944_1_143

theorem ec70422_944_1_146 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70422_944_1_143 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70422_944_1_143 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec70422_944_1_143

@[reducible] noncomputable def ec70422_944_1_148 :
    Nat :=
  Nat.add ec70422_944_1_104 ec70422_944_1_113

@[reducible] noncomputable def ec70422_944_1_149 :
    Nat :=
  Nat.add ec70422_944_1_113 ec70422_944_1_100

@[reducible] noncomputable def ec70422_944_1_150 :
    Nat :=
  Nat.add ec70422_944_1_112 ec70422_944_1_109

@[reducible] noncomputable def ec70422_944_1_151 :
    Nat :=
  Nat.add ec70422_944_1_122 ec70422_944_1_85

@[reducible] noncomputable def ec70422_944_1_152 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 67108862)) ec70422_944_1_148

@[reducible] noncomputable def ec70422_944_1_153 :
    Nat :=
  Nat.add ec70422_944_1_108 ec70422_944_1_115

@[reducible] noncomputable def ec70422_944_1_154 :
    Nat :=
  ec70422_944_1_2 ec70422_944_1_150

@[reducible] noncomputable def ec70422_944_1_155 :
    Nat :=
  ec70422_944_1_2 ec70422_944_1_153

@[reducible] noncomputable def ec70422_944_1_157 :
    Nat :=
  Nat.add ec70422_944_1_98 ec70422_944_1_132

@[reducible] noncomputable def ec70422_944_1_158 :
    Nat :=
  Nat.add ec70422_944_1_117 ec70422_944_1_124

@[reducible] noncomputable def ec70422_944_1_159 :
    Nat :=
  Nat.add ec70422_944_1_127 ec70422_944_1_118

@[reducible] noncomputable def ec70422_944_1_160 :
    Nat :=
  ec70422_944_1_2 ec70422_944_1_158

@[reducible] noncomputable def ec70422_944_1_162 :
    Nat :=
  Nat.add ec70422_944_1_92 ec70422_944_1_149

@[reducible] noncomputable def ec70422_944_1_164 :
    Nat :=
  Nat.add ec70422_944_1_152 ec70422_944_1_111

@[reducible] noncomputable def ec70422_944_1_165 :
    Nat :=
  Nat.add ec70422_944_1_125 ec70422_944_1_140

theorem ec70422_944_1_166 :
    ∀ (x : Real) (d : Nat) (x_1 : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1040) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1040) ec70422_944_1_42 (ec70422_944_1_161 x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1040) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1040) d x_1 t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1040) ec70422_944_1_42 (ec70422_944_1_161 x) d t :=
  fun (x : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1040) ec70422_944_1_42 (ec70422_944_1_161 x)

theorem ec70422_944_1_167 :
    ∀ (x : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1040) ec70422_944_1_42 (ec70422_944_1_161 x) ec70422_944_1_42 (ec70422_944_1_161 x) :=
  fun (x : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1040) ec70422_944_1_42 (ec70422_944_1_161 x)

theorem ec70422_944_1_168 :
    ∀ (x : Real) (d : Nat) (x_1 : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1040) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1040) ec70422_944_1_42 (ec70422_944_1_161 x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1040) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1040) d x_1 t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1040) ec70422_944_1_42 (ec70422_944_1_161 x)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x_1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_944_1_42 d) :=
  fun (x : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1040) ec70422_944_1_42 (ec70422_944_1_161 x)

theorem ec70422_944_1_169 :
    ∀ (x : Real) (d : Nat) (x_1 : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1040) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1040) ec70422_944_1_42 (ec70422_944_1_161 x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1040) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1040) d x_1 t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1040) ec70422_944_1_42 (ec70422_944_1_161 x)) x_1 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_944_1_42 d) :=
  fun (x : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1040) ec70422_944_1_42 (ec70422_944_1_161 x)

theorem ec70422_944_1_171 :
    ∀ (x x_1 y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_944_1_170 x) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x_1) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_944_1_170 x) y l → @LE.le.{0} Real Real.instLE x_1 y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_944_1_170 x) (Nat.add k l) Bool.false :=
  fun (x : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec70422_944_1_170 x)

theorem ec70422_944_1_172 :
    ∀ (x : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_944_1_170 x) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_944_1_170 x) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_944_1_170 x) (Nat.add k l) (Bool.or s t) :=
  fun (x : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec70422_944_1_170 x)

theorem ec70422_944_1_173 :
    ∀ (x : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_944_1_170 x) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_944_1_170 x) (Nat.mul (Nat.succ n) k) s :=
  fun (x : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec70422_944_1_170 x)

theorem ec70422_944_1_174 :
    ∀ (x x_1 : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_944_1_170 x) x_1 k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_944_1_170 x) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x_1) (Nat.mul n k) :=
  fun (x : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec70422_944_1_170 x)

theorem ec70422_944_1_175 :
    ∀ (x x_1 y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_944_1_170 x) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x_1) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_944_1_170 x) y l → @LT.lt.{0} Real Real.instLT x_1 y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_944_1_170 x) (Nat.add k l) Bool.true :=
  fun (x : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec70422_944_1_170 x)

theorem ec70422_944_1_176 :
    ∀ (x x_1 : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_944_1_170 x) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x_1) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_944_1_170 x) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x_1)) (Nat.mul n k) :=
  fun (x : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec70422_944_1_170 x)

@[reducible] noncomputable def ec70422_944_1_177 :
    Nat :=
  ec70422_944_1_0 ec70422_944_1_165

theorem ec70422_944_1_178 :
    ∀ (x : Real) (d : Nat) (x_1 : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec70422_944_1_51 (ec70422_944_1_163 x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x_1 t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec70422_944_1_51 (ec70422_944_1_163 x) d t :=
  fun (x : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 16) ec70422_944_1_51 (ec70422_944_1_163 x)

theorem ec70422_944_1_180 :
    ∀ (x : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec70422_944_1_51 (ec70422_944_1_163 x) ec70422_944_1_51 (ec70422_944_1_163 x) :=
  fun (x : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 16) ec70422_944_1_51 (ec70422_944_1_163 x)

theorem ec70422_944_1_181 :
    ∀ (x : Real) (d : Nat) (x_1 : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec70422_944_1_51 (ec70422_944_1_163 x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x_1 t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec70422_944_1_51 (ec70422_944_1_163 x)) x_1 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_944_1_51 d) :=
  fun (x : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 16) ec70422_944_1_51 (ec70422_944_1_163 x)

theorem ec70422_944_1_182 :
    ∀ (x : Real) (d : Nat) (x_1 : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec70422_944_1_51 (ec70422_944_1_163 x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x_1 t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec70422_944_1_51 (ec70422_944_1_163 x)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x_1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_944_1_51 d) :=
  fun (x : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 16) ec70422_944_1_51 (ec70422_944_1_163 x)

theorem ec70422_944_1_183 :
    ∀ (x : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_944_1_179 x) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_944_1_179 x) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_944_1_179 x) (Nat.add k l) (Bool.or s t) :=
  fun (x : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec70422_944_1_179 x)

@[reducible] noncomputable def ec70422_944_1_186 :
    Nat :=
  Nat.add ec70422_944_1_138 ec70422_944_1_162

@[reducible] noncomputable def ec70422_944_1_187 :
    Nat :=
  Nat.add ec70422_944_1_154 ec70422_944_1_160

theorem ec70422_944_1_188 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec70422_944_1_15 ec70422_944_1_129 ec70422_944_1_10 ec70422_944_1_63 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 44) ec70422_944_1_15 ec70422_944_1_129 ec70422_944_1_10 ec70422_944_1_89 ec70422_944_1_63 ec70422_944_1_134

theorem ec70422_944_1_189 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec70422_944_1_16 ec70422_944_1_131 ec70422_944_1_8 ec70422_944_1_60 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 680) ec70422_944_1_16 ec70422_944_1_131 ec70422_944_1_8 ec70422_944_1_105 ec70422_944_1_60 ec70422_944_1_141

theorem ec70422_944_1_190 :
    ∀ (x : Real) (d : Nat) (x_1 : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4416032145408) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4416032145408) ec70422_944_1_76 (ec70422_944_1_185 x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4416032145408) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4416032145408) d x_1 t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4416032145408) ec70422_944_1_76 (ec70422_944_1_185 x)) x_1 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_944_1_76 d) :=
  fun (x : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4416032145408) ec70422_944_1_76 (ec70422_944_1_185 x)

theorem ec70422_944_1_191 :
    ∀ (x : Real) (d : Nat) (x_1 : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4416032145408) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4416032145408) ec70422_944_1_76 (ec70422_944_1_185 x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4416032145408) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4416032145408) d x_1 t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4416032145408) ec70422_944_1_76 (ec70422_944_1_185 x)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x_1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_944_1_76 d) :=
  fun (x : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4416032145408) ec70422_944_1_76 (ec70422_944_1_185 x)

theorem ec70422_944_1_192 :
    ∀ (x : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4416032145408) ec70422_944_1_76 (ec70422_944_1_185 x) ec70422_944_1_76 (ec70422_944_1_185 x) :=
  fun (x : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4416032145408) ec70422_944_1_76 (ec70422_944_1_185 x)

theorem ec70422_944_1_193 :
    ∀ (x : Real) (d : Nat) (x_1 : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4416032145408) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4416032145408) ec70422_944_1_76 (ec70422_944_1_185 x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4416032145408) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4416032145408) d x_1 t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4416032145408) ec70422_944_1_76 (ec70422_944_1_185 x) d t :=
  fun (x : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4416032145408) ec70422_944_1_76 (ec70422_944_1_185 x)

theorem ec70422_944_1_195 :
    ∀ (x : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_944_1_194 x) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_944_1_194 x) (Nat.mul (Nat.succ n) k) s :=
  fun (x : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec70422_944_1_194 x)

theorem ec70422_944_1_196 :
    ∀ (x x_1 y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_944_1_194 x) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x_1) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_944_1_194 x) y l → @Eq.{1} Real y x_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_944_1_194 x) (Nat.add k l) Bool.false :=
  fun (x : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec70422_944_1_194 x)

theorem ec70422_944_1_197 :
    ∀ (x : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_944_1_194 x) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_944_1_194 x) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_944_1_194 x) (Nat.add k l) (Bool.or s t) :=
  fun (x : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec70422_944_1_194 x)

theorem ec70422_944_1_198 :
    ∀ (x x_1 y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_944_1_194 x) x_1 k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_944_1_194 x) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_944_1_194 x) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x_1 y) (Nat.add k l) :=
  fun (x : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec70422_944_1_194 x)

theorem ec70422_944_1_199 :
    ∀ (x x_1 y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_944_1_194 x) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x_1) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_944_1_194 x) y l → @LT.lt.{0} Real Real.instLT x_1 y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_944_1_194 x) (Nat.add k l) Bool.true :=
  fun (x : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec70422_944_1_194 x)

theorem ec70422_944_1_200 :
    ∀ (x x_1 : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_944_1_194 x) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x_1) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_944_1_194 x) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x_1)) (Nat.mul n k) :=
  fun (x : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec70422_944_1_194 x)

theorem ec70422_944_1_201 :
    ∀ (x x_1 : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_944_1_194 x) x_1 k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_944_1_194 x) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x_1) (Nat.mul n k) :=
  fun (x : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec70422_944_1_194 x)

@[reducible] noncomputable def ec70422_944_1_202 :
    Nat :=
  Nat.add ec70422_944_1_177 ec70422_944_1_155

@[reducible] noncomputable def ec70422_944_1_203 :
    Nat :=
  Nat.add ec70422_944_1_164 ec70422_944_1_187

theorem ec70422_944_1_204 :
    ∀ (x : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1040) ec70422_944_1_42 (ec70422_944_1_161 x) ec70422_944_1_32 (ec70422_944_1_128 x) :=
  fun (x : Real) ↦ ec70422_944_1_166 x ec70422_944_1_32 ec70422_944_1_105 (ec70422_944_1_128 x) (ec70422_944_1_167 x)

theorem ec70422_944_1_205 :
    ∀ (x : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec70422_944_1_51 (ec70422_944_1_163 x) ec70422_944_1_29 (ec70422_944_1_147 x) :=
  fun (x : Real) ↦ ec70422_944_1_178 x ec70422_944_1_29 (ec70422_944_1_86 x) (ec70422_944_1_147 x) (ec70422_944_1_180 x)

@[reducible] noncomputable def ec70422_944_1_206 :
    Nat :=
  Nat.add ec70422_944_1_186 ec70422_944_1_202

theorem ec70422_944_1_207 :
    ∀ (x : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1040) ec70422_944_1_42 (ec70422_944_1_161 x) ec70422_944_1_14 (ec70422_944_1_97 x) :=
  fun (x : Real) ↦ ec70422_944_1_166 x ec70422_944_1_14 ec70422_944_1_38 (ec70422_944_1_97 x) (ec70422_944_1_204 x)

theorem ec70422_944_1_208 :
    ∀ (x : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4416032145408) ec70422_944_1_76 (ec70422_944_1_185 x) ec70422_944_1_68 (ec70422_944_1_184 x) :=
  fun (x : Real) ↦ ec70422_944_1_193 x ec70422_944_1_68 (ec70422_944_1_1 x) (ec70422_944_1_184 x) (ec70422_944_1_192 x)

theorem ec70422_944_1_209 :
    ∀ (x : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec70422_944_1_51 (ec70422_944_1_163 x) ec70422_944_1_17 (ec70422_944_1_93 x) :=
  fun (x : Real) ↦ ec70422_944_1_178 x ec70422_944_1_17 (ec70422_944_1_106 x) (ec70422_944_1_93 x) (ec70422_944_1_205 x)

theorem ec70422_944_1_210 :
    ∀ (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1040) ec70422_944_1_42 (ec70422_944_1_161 x)) ec70422_944_1_23 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_944_1_42 ec70422_944_1_9) :=
  fun (x : Real) ↦ ec70422_944_1_169 x ec70422_944_1_9 ec70422_944_1_23 (ec70422_944_1_49 x) (ec70422_944_1_207 x)

theorem ec70422_944_1_211 :
    ∀ (x : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1040) ec70422_944_1_42 (ec70422_944_1_161 x) ec70422_944_1_9 (ec70422_944_1_49 x) :=
  fun (x : Real) ↦ ec70422_944_1_166 x ec70422_944_1_9 ec70422_944_1_23 (ec70422_944_1_49 x) (ec70422_944_1_207 x)

theorem ec70422_944_1_212 :
    ∀ (x : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec70422_944_1_51 (ec70422_944_1_163 x) ec70422_944_1_4 (ec70422_944_1_56 x) :=
  fun (x : Real) ↦ ec70422_944_1_178 x ec70422_944_1_4 (ec70422_944_1_7 x) (ec70422_944_1_56 x) (ec70422_944_1_209 x)

theorem ec70422_944_1_213 :
    ∀ (x : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4416032145408) ec70422_944_1_76 (ec70422_944_1_185 x) ec70422_944_1_58 (ec70422_944_1_156 x) :=
  fun (x : Real) ↦ ec70422_944_1_193 x ec70422_944_1_58 (ec70422_944_1_96 x) (ec70422_944_1_156 x) (ec70422_944_1_208 x)

theorem ec70422_944_1_214 :
    ∀ (x : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4416032145408) ec70422_944_1_76 (ec70422_944_1_185 x) ec70422_944_1_41 (ec70422_944_1_136 x) :=
  fun (x : Real) ↦ ec70422_944_1_193 x ec70422_944_1_41 (Real.exp x) (ec70422_944_1_136 x) (ec70422_944_1_213 x)

theorem ec70422_944_1_215 :
    ∀ (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4416032145408) ec70422_944_1_76 (ec70422_944_1_185 x)) (Real.exp x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_944_1_76 ec70422_944_1_41) :=
  fun (x : Real) ↦ ec70422_944_1_190 x ec70422_944_1_41 (Real.exp x) (ec70422_944_1_136 x) (ec70422_944_1_213 x)

theorem ec70422_944_1_216 :
    ∀ (x : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4416032145408) ec70422_944_1_76 (ec70422_944_1_185 x) ec70422_944_1_31 (ec70422_944_1_119 x) :=
  fun (x : Real) ↦ ec70422_944_1_193 x ec70422_944_1_31 (ec70422_944_1_18 x) (ec70422_944_1_119 x) (ec70422_944_1_214 x)

theorem ec70422_944_1_217 :
    ∀ (x : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4416032145408) ec70422_944_1_76 (ec70422_944_1_185 x) ec70422_944_1_19 (ec70422_944_1_99 x) :=
  fun (x : Real) ↦ ec70422_944_1_193 x ec70422_944_1_19 x (ec70422_944_1_99 x) (ec70422_944_1_216 x)

theorem ec70422_944_1_218 :
    ∀ (x : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4416032145408) ec70422_944_1_76 (ec70422_944_1_185 x) ec70422_944_1_3 (ec70422_944_1_43 x) :=
  fun (x : Real) ↦ ec70422_944_1_193 x ec70422_944_1_3 ec70422_944_1_23 (ec70422_944_1_43 x) (ec70422_944_1_217 x)

theorem ec70422_944_1_219 :
    ∀ (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4416032145408) ec70422_944_1_76 (ec70422_944_1_185 x)) ec70422_944_1_23 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_944_1_76 ec70422_944_1_3) :=
  fun (x : Real) ↦ ec70422_944_1_190 x ec70422_944_1_3 ec70422_944_1_23 (ec70422_944_1_43 x) (ec70422_944_1_217 x)

theorem ec70422_944_1_220 :
    ∀ (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_944_1_194 x) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec70422_944_1_23) (Nat.mul (nat_lit 1048576) ec70422_944_1_90) :=
  fun (x : Real) ↦ ec70422_944_1_201 x ec70422_944_1_23 ec70422_944_1_90 (nat_lit 1048576) (ec70422_944_1_219 x)

theorem ec70422_944_1_221 :
    ∀ (x : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_944_1_194 x) (Nat.add ec70422_944_1_152 ec70422_944_1_111) (Bool.or Bool.true Bool.true) :=
  fun (x : Real) (hx : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) x) ↦ ec70422_944_1_197 x ec70422_944_1_152 ec70422_944_1_111 Bool.true Bool.true (ec70422_944_1_195 x ec70422_944_1_148 Bool.true (nat_lit 67108862) (ec70422_944_1_199 x ec70422_944_1_35 (Real.exp x) ec70422_944_1_104 ec70422_944_1_113 (ec70422_944_1_200 x ec70422_944_1_23 ec70422_944_1_87 (nat_lit 16384) (ec70422_944_1_191 x ec70422_944_1_3 ec70422_944_1_23 (ec70422_944_1_43 x) (ec70422_944_1_217 x))) (ec70422_944_1_215 x) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (Real.exp x) ec70422_944_1_35 (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (Real.exp x) ec70422_944_1_35) (ec70422_944_1_13 x) ec70422_944_1_126 (ec70422_944_1_20 (nat_lit 14) (Real.exp x) ec70422_944_1_23 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false x).1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 1040) ec70422_944_1_42 (ec70422_944_1_161 x) (Nat.add ec70422_944_1_157 ec70422_944_1_151) ec70422_944_1_126 (ec70422_944_1_13 x) (Nat.add ec70422_944_1_73 ec70422_944_1_94) (ec70422_944_1_55 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec70422_944_1_170 x) ec70422_944_1_38 ec70422_944_1_110 ec70422_944_1_73 ec70422_944_1_94 (ec70422_944_1_169 x ec70422_944_1_14 ec70422_944_1_38 (ec70422_944_1_97 x) (ec70422_944_1_204 x)) (ec70422_944_1_174 x ec70422_944_1_105 ec70422_944_1_84 (nat_lit 14) (ec70422_944_1_169 x ec70422_944_1_32 ec70422_944_1_105 (ec70422_944_1_128 x) (ec70422_944_1_167 x)))) (ec70422_944_1_168 x (nat_lit 1) (ec70422_944_1_13 x) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1040)) (ec70422_944_1_211 x)) (nat_lit 9) (@Eq.refl.{1} Bool Bool.true) (ec70422_944_1_172 x ec70422_944_1_157 ec70422_944_1_151 Bool.true Bool.true (ec70422_944_1_172 x ec70422_944_1_98 ec70422_944_1_132 Bool.false Bool.true (ec70422_944_1_173 x ec70422_944_1_83 Bool.false (nat_lit 9) (ec70422_944_1_171 x ec70422_944_1_38 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70422_944_1_72 (nat_lit 0) (ec70422_944_1_168 x ec70422_944_1_14 ec70422_944_1_38 (ec70422_944_1_97 x) (ec70422_944_1_204 x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec70422_944_1_170 x)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec70422_944_1_38 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false)))) (ec70422_944_1_173 x ec70422_944_1_130 Bool.true (nat_lit 13) (ec70422_944_1_175 x ec70422_944_1_107 ec70422_944_1_36 ec70422_944_1_88 ec70422_944_1_75 (ec70422_944_1_176 x ec70422_944_1_105 ec70422_944_1_79 (nat_lit 10) (ec70422_944_1_168 x ec70422_944_1_32 ec70422_944_1_105 (ec70422_944_1_128 x) (ec70422_944_1_167 x))) (ec70422_944_1_174 x ec70422_944_1_23 ec70422_944_1_66 (nat_lit 7) (ec70422_944_1_210 x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 680) ec70422_944_1_16 ec70422_944_1_131 (Nat.add ec70422_944_1_61 ec70422_944_1_45) ec70422_944_1_107 ec70422_944_1_36 (Nat.mul (nat_lit 10) ec70422_944_1_44) (Nat.mul (nat_lit 7) ec70422_944_1_30) (ec70422_944_1_145 ec70422_944_1_105 ec70422_944_1_44 (nat_lit 10) (ec70422_944_1_142 ec70422_944_1_8 ec70422_944_1_105 ec70422_944_1_60 ec70422_944_1_141)) (ec70422_944_1_146 ec70422_944_1_23 ec70422_944_1_30 (nat_lit 7) (ec70422_944_1_144 (nat_lit 1) ec70422_944_1_23 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec70422_944_1_189)) (nat_lit 9) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec70422_944_1_143 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec70422_944_1_105) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec70422_944_1_23) ec70422_944_1_61 ec70422_944_1_45 (ec70422_944_1_146 ec70422_944_1_105 ec70422_944_1_47 (nat_lit 100) (ec70422_944_1_144 ec70422_944_1_8 ec70422_944_1_105 ec70422_944_1_60 ec70422_944_1_141)) (ec70422_944_1_145 ec70422_944_1_23 ec70422_944_1_33 (nat_lit 70) (ec70422_944_1_142 (nat_lit 1) ec70422_944_1_23 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec70422_944_1_189)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2))))) (ec70422_944_1_172 x ec70422_944_1_122 ec70422_944_1_85 Bool.false Bool.true (ec70422_944_1_173 x ec70422_944_1_116 Bool.false (nat_lit 9) (ec70422_944_1_171 x ec70422_944_1_39 (ec70422_944_1_13 x) ec70422_944_1_70 ec70422_944_1_57 (ec70422_944_1_176 x ec70422_944_1_23 ec70422_944_1_65 (nat_lit 10) (ec70422_944_1_168 x ec70422_944_1_9 ec70422_944_1_23 (ec70422_944_1_49 x) (ec70422_944_1_207 x))) (ec70422_944_1_169 x (nat_lit 1) (ec70422_944_1_13 x) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1040)) (ec70422_944_1_211 x)) (ec70422_944_1_46 x (ec70422_944_1_13 x) (ec70422_944_1_46 ec70422_944_1_89 x (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec70422_944_1_89 ec70422_944_1_39 ec70422_944_1_123) hx) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec70422_944_1_13 x) x (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false x).2)))) (ec70422_944_1_173 x ec70422_944_1_69 Bool.true (nat_lit 1) (ec70422_944_1_175 x OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70422_944_1_23 (nat_lit 0) ec70422_944_1_66 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec70422_944_1_170 x)) (ec70422_944_1_210 x) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))))))))) (ec70422_944_1_195 x ec70422_944_1_102 Bool.true (nat_lit 1030791086079) (ec70422_944_1_199 x OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70422_944_1_23 (nat_lit 0) ec70422_944_1_90 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec70422_944_1_194 x)) (ec70422_944_1_219 x) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

theorem ec70422_944_1_222 :
    ∀ (x : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_944_1_194 x) ec70422_944_1_187 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_944_1_194 x) (Nat.add ec70422_944_1_164 ec70422_944_1_187) (Bool.or Bool.true Bool.false) :=
  fun (x : Real) (hx : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) x) ↦ ec70422_944_1_197 x ec70422_944_1_164 ec70422_944_1_187 Bool.true Bool.false (ec70422_944_1_221 x hx)

theorem ec70422_944_1_223 :
    ∀ (x : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_944_1_194 x) (Nat.add ec70422_944_1_164 ec70422_944_1_187) (Bool.or Bool.true Bool.false) :=
  fun (x : Real) (hx : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) x) ↦ ec70422_944_1_222 x hx (ec70422_944_1_197 x ec70422_944_1_154 ec70422_944_1_160 Bool.false Bool.false (ec70422_944_1_195 x ec70422_944_1_150 Bool.false (nat_lit 67108863) (ec70422_944_1_196 x (Real.exp x) (ec70422_944_1_18 x) ec70422_944_1_112 ec70422_944_1_109 (ec70422_944_1_191 x ec70422_944_1_41 (Real.exp x) (ec70422_944_1_136 x) (ec70422_944_1_213 x)) (ec70422_944_1_190 x ec70422_944_1_31 (ec70422_944_1_18 x) (ec70422_944_1_119 x) (ec70422_944_1_214 x)) (ec70422_944_1_5 x).2)) (ec70422_944_1_195 x ec70422_944_1_158 Bool.false (nat_lit 67108863) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec70422_944_1_194 x) (ec70422_944_1_96 x) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) (ec70422_944_1_1 x)) ec70422_944_1_117 ec70422_944_1_124 (ec70422_944_1_191 x ec70422_944_1_58 (ec70422_944_1_96 x) (ec70422_944_1_156 x) (ec70422_944_1_208 x)) (ec70422_944_1_201 x (ec70422_944_1_1 x) ec70422_944_1_121 (nat_lit 64) (ec70422_944_1_190 x ec70422_944_1_68 (ec70422_944_1_1 x) (ec70422_944_1_184 x) (ec70422_944_1_192 x))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false x ec70422_944_1_21 (@Eq.refl.{1} Bool Bool.true)).2.2.1)))

theorem ec70422_944_1_224 :
    ∀ (x : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_944_1_194 x) ec70422_944_1_206 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_944_1_194 x) (Nat.add ec70422_944_1_203 ec70422_944_1_206) (Bool.or Bool.true Bool.true) :=
  fun (x : Real) (hx : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) x) ↦ ec70422_944_1_197 x ec70422_944_1_203 ec70422_944_1_206 Bool.true Bool.true (ec70422_944_1_223 x hx)

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts
end


