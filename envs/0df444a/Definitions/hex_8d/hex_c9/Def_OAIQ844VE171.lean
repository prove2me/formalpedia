-- Prove2me | Definitions.hex_8d.hex_c9.Def_OAIQ844VE171
-- name    : OAIQ844VE171
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T18:06:10.611514+00:00
-- url     : https://prove2.me/theorems/8dc9bf09-2c38-5d4e-903e-49dfd3cd302f
-- title:
--   Definitions bundle OAIQ844VE171 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 428 declarations of OpenAI's Lean: 286 definitions and 142 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1120_1_289`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1120_1_290`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1120_1_319`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1120_1_329`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1120_1_351`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_1003`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_1004`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_1009`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_1010`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_1013`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_1014`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_102`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_1020`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_1022`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_1029`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_103`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_1031`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_1032`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_1034`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_1039`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_1049`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_1056`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_1057`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_1058`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_1061`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_1067`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_1069`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_1071`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_109`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_113`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_115`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_116`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_118`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_194`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_197`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_207`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_231`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_336`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_361`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_38` and 246 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_ChartCertificate`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ChartCertificate.lean), [`EffectiveVojta_Jacobian_LabelLifts`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/LabelLifts.lean), [`EffectiveVojta_Jacobian_WittLengthThreshold`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/WittLengthThreshold.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE147`, `OAIQ844VE148`, `OAIQ844VE149` and `OAIQ844VE151` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE189`, `OAIQ844VE190` and `OAIQ844VE191`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Algebra.Ring.TransferInstance
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Polynomial.CauchyBound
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
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Perfect
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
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
import Mathlib.NumberTheory.ClassNumber.AdmissibleAbs
import Mathlib.NumberTheory.ClassNumber.Finite
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.Height.NumberField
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
import Mathlib.RingTheory.Finiteness.Subalgebra
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.WittVector.Identities
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.ProxyType
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_6e.hex_93.Def_OAIQ844VE147
import Definitions.hex_8c.hex_be.Def_OAIQ844VE148
import Definitions.hex_8b.hex_c8.Def_OAIQ844VE149
import Definitions.hex_ee.hex_3c.Def_OAIQ844VE151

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
@[reducible] noncomputable def ec76064_3062_1_496 :
    Nat :=
  ec76064_3062_1_492 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_508 :
    Nat :=
  ec76064_3062_1_494 ec76064_3062_1_46

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_509 :
    Nat :=
  ec76064_3062_1_492 ec76064_3062_1_46

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_516 :
    Nat :=
  ec76064_3062_1_494 ec76064_3062_1_98

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_517 :
    Nat :=
  ec76064_3062_1_492 ec76064_3062_1_98

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_520 :
    Nat :=
  Nat.mul (nat_lit 594) ec76064_3062_1_509

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_524 :
    Nat :=
  ec76064_3062_1_18 ec76064_3062_1_510

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_537 :
    Nat :=
  ec76064_3062_1_494 ec76064_3062_1_149

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_543 :
    Nat :=
  Nat.mul (nat_lit 4) ec76064_3062_1_537

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_548 :
    Nat :=
  ec76064_3062_1_492 ec76064_3062_1_210

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_549 :
    Nat :=
  Nat.mul (nat_lit 20) ec76064_3062_1_535

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_552 :
    Nat :=
  Nat.mul (nat_lit 8) ec76064_3062_1_537

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_556 :
    Nat :=
  ec76064_3062_1_492 ec76064_3062_1_257

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_562 :
    Nat :=
  ec76064_3062_1_494 ec76064_3062_1_257

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_574 :
    Nat :=
  ec76064_3062_1_492 ec76064_3062_1_302

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_575 :
    Nat :=
  ec76064_3062_1_494 ec76064_3062_1_302

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_583 :
    Nat :=
  ec76064_3062_1_494 ec76064_3062_1_321

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_584 :
    Nat :=
  ec76064_3062_1_492 ec76064_3062_1_321

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_590 :
    Nat :=
  ec76064_3062_1_494 ec76064_3062_1_349

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_595 :
    Nat :=
  ec76064_3062_1_492 ec76064_3062_1_349

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_604 :
    Nat :=
  ec76064_3062_1_492 ec76064_3062_1_368

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_609 :
    Nat :=
  ec76064_3062_1_494 ec76064_3062_1_368

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_641 :
    Nat :=
  ec76064_3062_1_492 ec76064_3062_1_391

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_648 :
    Nat :=
  ec76064_3062_1_494 ec76064_3062_1_391

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_661 :
    Nat :=
  ec76064_3062_1_492 ec76064_3062_1_410

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_664 :
    Nat :=
  ec76064_3062_1_494 ec76064_3062_1_410

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_675 :
    Nat :=
  ec76064_3062_1_494 ec76064_3062_1_420

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_678 :
    Nat :=
  ec76064_3062_1_494 ec76064_3062_1_435

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_682 :
    Nat :=
  ec76064_3062_1_492 ec76064_3062_1_435

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_686 :
    Nat :=
  ec76064_3062_1_492 ec76064_3062_1_452

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_688 :
    Nat :=
  ec76064_3062_1_494 ec76064_3062_1_452

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_690 :
    Nat :=
  ec76064_3062_1_494 ec76064_3062_1_463

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_691 :
    Nat :=
  ec76064_3062_1_492 ec76064_3062_1_463

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_694 :
    Nat :=
  Nat.mul (nat_lit 1) ec76064_3062_1_686

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_697 :
    Nat :=
  ec76064_3062_1_492 ec76064_3062_1_480

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_699 :
    Nat :=
  ec76064_3062_1_494 ec76064_3062_1_480

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_703 :
    Nat :=
  Nat.mul (nat_lit 256) ec76064_3062_1_699

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_718 :
    Nat :=
  Nat.add ec76064_3062_1_496 ec76064_3062_1_508

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_732 :
    Nat :=
  ec76064_3062_1_18 ec76064_3062_1_718

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_738 :
    Nat :=
  Nat.add ec76064_3062_1_549 ec76064_3062_1_516

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_740 :
    Nat :=
  ec76064_3062_1_62 ec76064_3062_1_738

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_745 :
    Nat :=
  Nat.add ec76064_3062_1_548 ec76064_3062_1_543

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_749 :
    Nat :=
  ec76064_3062_1_62 ec76064_3062_1_745

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_751 :
    Nat :=
  Nat.add ec76064_3062_1_595 ec76064_3062_1_552

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_754 :
    Nat :=
  Nat.add ec76064_3062_1_517 ec76064_3062_1_664

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_755 :
    Nat :=
  Nat.add ec76064_3062_1_641 ec76064_3062_1_537

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_756 :
    Nat :=
  Nat.add ec76064_3062_1_574 ec76064_3062_1_584

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_759 :
    Nat :=
  ec76064_3062_1_62 ec76064_3062_1_751

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_763 :
    Nat :=
  Nat.add ec76064_3062_1_604 ec76064_3062_1_562

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_764 :
    Nat :=
  ec76064_3062_1_62 ec76064_3062_1_754

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_765 :
    Nat :=
  ec76064_3062_1_55 ec76064_3062_1_755

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_766 :
    Nat :=
  Nat.add ec76064_3062_1_590 ec76064_3062_1_583

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_767 :
    Nat :=
  Nat.add ec76064_3062_1_509 ec76064_3062_1_688

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_771 :
    Nat :=
  ec76064_3062_1_62 ec76064_3062_1_763

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_773 :
    Nat :=
  Nat.add ec76064_3062_1_676 ec76064_3062_1_546

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_775 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 191)) ec76064_3062_1_767

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_776 :
    Nat :=
  ec76064_3062_1_62 ec76064_3062_1_766

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_777 :
    Nat :=
  ec76064_3062_1_62 ec76064_3062_1_773

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_782 :
    Nat :=
  Nat.add ec76064_3062_1_520 ec76064_3062_1_703

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_784 :
    Nat :=
  Nat.add ec76064_3062_1_575 ec76064_3062_1_688

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_785 :
    Nat :=
  Nat.add ec76064_3062_1_556 ec76064_3062_1_691

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_791 :
    Nat :=
  Nat.add ec76064_3062_1_682 ec76064_3062_1_648

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_794 :
    Nat :=
  ec76064_3062_1_55 ec76064_3062_1_791

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_806 :
    Nat :=
  Nat.add ec76064_3062_1_688 ec76064_3062_1_690

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_809 :
    Nat :=
  ec76064_3062_1_62 ec76064_3062_1_806

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_812 :
    Nat :=
  Nat.add ec76064_3062_1_694 ec76064_3062_1_697

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_828 :
    Nat :=
  Nat.add ec76064_3062_1_777 ec76064_3062_1_524

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_830 :
    Nat :=
  Nat.add ec76064_3062_1_756 ec76064_3062_1_609

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_835 :
    Nat :=
  ec76064_3062_1_62 ec76064_3062_1_830

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_839 :
    Nat :=
  Nat.add ec76064_3062_1_732 ec76064_3062_1_740

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_841 :
    Nat :=
  Nat.add ec76064_3062_1_661 ec76064_3062_1_784

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_842 :
    Nat :=
  Nat.add ec76064_3062_1_785 ec76064_3062_1_675

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_844 :
    Nat :=
  ec76064_3062_1_62 ec76064_3062_1_841

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_845 :
    Nat :=
  ec76064_3062_1_62 ec76064_3062_1_842

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_858 :
    Nat :=
  Nat.add ec76064_3062_1_812 ec76064_3062_1_678

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_860 :
    Nat :=
  Nat.add ec76064_3062_1_749 ec76064_3062_1_776

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_861 :
    Nat :=
  ec76064_3062_1_55 ec76064_3062_1_858

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_863 :
    Nat :=
  Nat.add ec76064_3062_1_765 ec76064_3062_1_764

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_877 :
    Nat :=
  Nat.add ec76064_3062_1_771 ec76064_3062_1_794

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_883 :
    Nat :=
  Nat.add ec76064_3062_1_809 ec76064_3062_1_782

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_892 :
    Nat :=
  Nat.add ec76064_3062_1_861 ec76064_3062_1_775

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_894 :
    Nat :=
  Nat.add ec76064_3062_1_828 ec76064_3062_1_839

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_896 :
    Nat :=
  Nat.add ec76064_3062_1_759 ec76064_3062_1_877

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_898 :
    Nat :=
  Nat.add ec76064_3062_1_844 ec76064_3062_1_845

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_909 :
    Nat :=
  Nat.add ec76064_3062_1_835 ec76064_3062_1_898

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_910 :
    Nat :=
  Nat.add ec76064_3062_1_860 ec76064_3062_1_896

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_912 :
    Nat :=
  Nat.add ec76064_3062_1_892 ec76064_3062_1_883

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_938 :
    Nat :=
  Nat.add ec76064_3062_1_863 ec76064_3062_1_909

omit [Fintype I] in
theorem ec76064_3062_1_939 :
    ∀ (m : Nat) (K : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_3062_1_921 m K) (ec76064_3062_1_40 K) ec76064_3062_1_537 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_3062_1_921 m K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (ec76064_3062_1_40 K)) (Nat.mul n ec76064_3062_1_537) :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_926 m K (ec76064_3062_1_40 K) ec76064_3062_1_537

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_945 :
    Nat :=
  Nat.add ec76064_3062_1_894 ec76064_3062_1_910

omit [Fintype I] in
theorem ec76064_3062_1_965 :
    ∀ (K : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero K :=
  fun (K : Real) (hK : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec76064_3062_1_376 K ec76064_3062_1_963 hK

omit [Fintype I] in
theorem ec76064_3062_1_967 :
    ∀ (K : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K ec76064_3062_1_94) :=
  fun (K : Real) (hK : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K) ↦ (ec76064_3062_1_269 K).1 (ec76064_3062_1_965 K hK)

omit [Fintype I] in
theorem ec76064_3062_1_968 :
    ∀ (K : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Inv.inv.{0} Real Real.instInv (ec76064_3062_1_360 K)) :=
  fun (K : Real) (hK : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K) ↦ (ec76064_3062_1_385 K).2.1 ((ec76064_3062_1_268 K).1 (ec76064_3062_1_965 K hK))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_970 :
    Nat :=
  Nat.add ec76064_3062_1_912 ec76064_3062_1_938

omit [Fintype I] in
theorem ec76064_3062_1_971 :
    ∀ (K : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec76064_3062_1_481 K) :=
  fun (K : Real) (hK : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec76064_3062_1_397 K) (ec76064_3062_1_481 K) (ec76064_3062_1_968 K hK) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec76064_3062_1_481 K) (ec76064_3062_1_397 K) (ec76064_3062_1_741 K))

omit [Fintype I] in
theorem ec76064_3062_1_972 :
    ∀ (m : Nat) (K : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K → @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 20) (instOfNatNat (nat_lit 20))))) (@Nat.cast.{0} Real Real.instNatCast m) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76064_3062_1_364 K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76064_3062_1_444 m)) :=
  fun (m : Nat) (K : Real) (hK : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K) (hm : @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 20) (instOfNatNat (nat_lit 20))))) (@Nat.cast.{0} Real Real.instNatCast m)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true (ec76064_3062_1_364 K) (ec76064_3062_1_444 m) (ec76064_3062_1_848 m K hm) (ec76064_3062_1_967 K hK)

omit [Fintype I] in
theorem ec76064_3062_1_975 :
    ∀ (m : Nat) (K : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K → @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 20) (instOfNatNat (nat_lit 20))))) (@Nat.cast.{0} Real Real.instNatCast m) → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.oddH m) :=
  fun (m : Nat) (K : Real) (hK : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K) (hm : @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 20) (instOfNatNat (nat_lit 20))))) (@Nat.cast.{0} Real Real.instNatCast m)) ↦ ec76064_3062_1_163 (ec76064_3062_1_515 m) (Nat.add ec76064_3062_1_185 ec76064_3062_1_372) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.oddH m) (nat_lit 0) ec76064_3062_1_202 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec76064_3062_1_563 m)) (ec76064_3062_1_557 m ec76064_3062_1_35 (OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.oddH m) (ec76064_3062_1_473 m) (ec76064_3062_1_566 m)) (nat_lit 1) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec76064_3062_1_563 m) ec76064_3062_1_185 ec76064_3062_1_372 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec76064_3062_1_563 m) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec76064_3062_1_444 m) (nat_lit 0) ec76064_3062_1_139 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec76064_3062_1_563 m)) (ec76064_3062_1_560 m (nat_lit 1) (ec76064_3062_1_444 m) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec76064_3062_1_804 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec76064_3062_1_364 K) (ec76064_3062_1_444 m) (ec76064_3062_1_967 K hK) (ec76064_3062_1_848 m K hm))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec76064_3062_1_563 m) (ec76064_3062_1_444 m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.oddH m)) ec76064_3062_1_142 ec76064_3062_1_234 (ec76064_3062_1_557 m (nat_lit 1) (ec76064_3062_1_444 m) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec76064_3062_1_804 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec76064_3062_1_563 m) (OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.oddH m) ec76064_3062_1_190 (nat_lit 2) (ec76064_3062_1_560 m ec76064_3062_1_35 (OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.oddH m) (ec76064_3062_1_473 m) (ec76064_3062_1_566 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec76064_3062_1_444 m) (OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.oddH m) Bool.false (nat_lit 2) (nat_lit 0) (ec76064_3062_1_436 m))))

omit [Fintype I] in
theorem ec76064_3062_1_977 :
    ∀ (m : Nat) (K : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K → @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 20) (instOfNatNat (nat_lit 20))))) (@Nat.cast.{0} Real Real.instNatCast m) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76064_3062_1_444 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.oddH m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (nat_lit 1))) :=
  fun (m : Nat) (K : Real) (hK : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K) (hm : @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 20) (instOfNatNat (nat_lit 20))))) (@Nat.cast.{0} Real Real.instNatCast m)) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.true (ec76064_3062_1_444 m) (OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.oddH m) Bool.false (nat_lit 2) (nat_lit 1) (ec76064_3062_1_436 m) (@Eq.refl.{1} Bool Bool.true)).1 (ec76064_3062_1_975 m K hK hm)

omit [Fintype I] in
theorem ec76064_3062_1_980 :
    ∀ (m : Nat) (K : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K → @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 20) (instOfNatNat (nat_lit 20))))) (@Nat.cast.{0} Real Real.instNatCast m) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.oddH m) (ec76064_3062_1_397 K))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.oddH m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76064_3062_1_397 K))) :=
  fun (m : Nat) (K : Real) (hK : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K) (hm : @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 20) (instOfNatNat (nat_lit 20))))) (@Nat.cast.{0} Real Real.instNatCast m)) ↦ (ec76064_3062_1_415 m K).2.2.2.2.2.2.2.2.2.2.1 ((ec76064_3062_1_415 m K).1 (ec76064_3062_1_975 m K hK hm) (ec76064_3062_1_968 K hK))

omit [Fintype I] in
theorem ec76064_3062_1_981 :
    ∀ (m : Nat) (K : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K → @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 20) (instOfNatNat (nat_lit 20))))) (@Nat.cast.{0} Real Real.instNatCast m) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_3062_1_474 K) (OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.oddH m)) :=
  fun (m : Nat) (K : Real) (hK : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K) (hm : @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 20) (instOfNatNat (nat_lit 20))))) (@Nat.cast.{0} Real Real.instNatCast m)) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec76064_3062_1_474 K) (OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.oddH m)).1 (ec76064_3062_1_971 K hK) (ec76064_3062_1_975 m K hK hm)

omit [Fintype I] in
theorem ec76064_3062_1_982 :
    ∀ (m : Nat) (K : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K → @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 20) (instOfNatNat (nat_lit 20))))) (@Nat.cast.{0} Real Real.instNatCast m) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76064_3062_1_704 m K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76064_3062_1_531 m K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 1) (nat_lit 2))) :=
  fun (m : Nat) (K : Real) (hK : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K) (hm : @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 20) (instOfNatNat (nat_lit 20))))) (@Nat.cast.{0} Real Real.instNatCast m)) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.true (ec76064_3062_1_704 m K) (ec76064_3062_1_531 m K) Bool.false (nat_lit 1) (nat_lit 2) (ec76064_3062_1_747 m K) (@Eq.refl.{1} Bool Bool.true)).1 (ec76064_3062_1_981 m K hK hm)

omit [Fintype I] in
theorem ec76064_3062_1_985 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14224) ec76064_3062_1_484 (ec76064_3062_1_919 m K)) ec76064_3062_1_81 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_3062_1_484 ec76064_3062_1_452) :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_922 m K ec76064_3062_1_452 ec76064_3062_1_81 (ec76064_3062_1_911 m K) (ec76064_3062_1_978 m K)

omit [Fintype I] in
theorem ec76064_3062_1_995 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_3062_1_921 m K) (ec76064_3062_1_40 K) ec76064_3062_1_537 → @LE.le.{0} Real Real.instLE ec76064_3062_1_389 (ec76064_3062_1_40 K) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_921 m K) (Nat.add ec76064_3062_1_641 ec76064_3062_1_537) Bool.false :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_935 m K ec76064_3062_1_389 (ec76064_3062_1_40 K) ec76064_3062_1_641 ec76064_3062_1_537 (ec76064_3062_1_923 m K ec76064_3062_1_391 ec76064_3062_1_389 (ec76064_3062_1_893 m K) (ec76064_3062_1_991 m K))

omit [Fintype I] in
theorem ec76064_3062_1_997 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14224) ec76064_3062_1_484 (ec76064_3062_1_919 m K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec76064_3062_1_470 m K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_3062_1_484 ec76064_3062_1_368) :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_923 m K ec76064_3062_1_368 (ec76064_3062_1_470 m K) (ec76064_3062_1_886 m K) (ec76064_3062_1_992 m K)

omit [Fintype I] in
theorem ec76064_3062_1_999 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14224) ec76064_3062_1_484 (ec76064_3062_1_919 m K)) (ec76064_3062_1_470 m K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_3062_1_484 ec76064_3062_1_368) :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_922 m K ec76064_3062_1_368 (ec76064_3062_1_470 m K) (ec76064_3062_1_886 m K) (ec76064_3062_1_992 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1001 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_921 m K) (Nat.mul (Nat.succ (nat_lit 31)) ec76064_3062_1_806) Bool.false :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_929 m K ec76064_3062_1_806 Bool.false (nat_lit 31) (ec76064_3062_1_931 m K ec76064_3062_1_107 ec76064_3062_1_78 ec76064_3062_1_688 ec76064_3062_1_690 (ec76064_3062_1_930 m K ec76064_3062_1_81 ec76064_3062_1_688 (ec76064_3062_1_985 m K)) (ec76064_3062_1_922 m K ec76064_3062_1_463 ec76064_3062_1_78 (ec76064_3062_1_914 m K) (ec76064_3062_1_974 m K)) ec76064_3062_1_36)

omit [Fintype I] in
theorem ec76064_3062_1_1007 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_3062_1_921 m K) (ec76064_3062_1_542 m K) ec76064_3062_1_562 → @Eq.{1} Real (ec76064_3062_1_542 m K) (ec76064_3062_1_470 m K) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_921 m K) (Nat.add ec76064_3062_1_604 ec76064_3062_1_562) Bool.false :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_931 m K (ec76064_3062_1_470 m K) (ec76064_3062_1_542 m K) ec76064_3062_1_604 ec76064_3062_1_562 (ec76064_3062_1_997 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1009 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14224) ec76064_3062_1_484 (ec76064_3062_1_919 m K)) (ec76064_3062_1_381 K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_3062_1_484 ec76064_3062_1_349) :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_922 m K ec76064_3062_1_349 (ec76064_3062_1_381 K) (ec76064_3062_1_874 m K) (ec76064_3062_1_998 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1010 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14224) ec76064_3062_1_484 (ec76064_3062_1_919 m K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec76064_3062_1_381 K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_3062_1_484 ec76064_3062_1_349) :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_923 m K ec76064_3062_1_349 (ec76064_3062_1_381 K) (ec76064_3062_1_874 m K) (ec76064_3062_1_998 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1011 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_921 m K) ec76064_3062_1_782 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_921 m K) (Nat.add ec76064_3062_1_809 ec76064_3062_1_782) (Bool.or Bool.false Bool.false) :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_927 m K ec76064_3062_1_809 ec76064_3062_1_782 Bool.false Bool.false (ec76064_3062_1_1001 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1013 :
    ∀ (m : Nat) (K : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K → @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 20) (instOfNatNat (nat_lit 20))))) (@Nat.cast.{0} Real Real.instNatCast m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_867 m K) (Nat.add ec76064_3062_1_267 ec76064_3062_1_370) (Bool.or Bool.true Bool.false) :=
  fun (m : Nat) (K : Real) (hK : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K) (hm : @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 20) (instOfNatNat (nat_lit 20))))) (@Nat.cast.{0} Real Real.instNatCast m)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec76064_3062_1_867 m K) ec76064_3062_1_267 ec76064_3062_1_370 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec76064_3062_1_867 m K) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec76064_3062_1_735 m K) (nat_lit 0) ec76064_3062_1_190 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec76064_3062_1_867 m K)) (ec76064_3062_1_868 m K ec76064_3062_1_35 (ec76064_3062_1_735 m K) (ec76064_3062_1_786 m K) (ec76064_3062_1_864 m K)) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec76064_3062_1_481 K) (ec76064_3062_1_531 m K)).1 (ec76064_3062_1_971 K hK) (ec76064_3062_1_981 m K hK hm))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec76064_3062_1_867 m K) (ec76064_3062_1_735 m K) (ec76064_3062_1_779 m K) ec76064_3062_1_202 ec76064_3062_1_183 (ec76064_3062_1_865 m K ec76064_3062_1_35 (ec76064_3062_1_735 m K) (ec76064_3062_1_786 m K) (ec76064_3062_1_864 m K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec76064_3062_1_867 m K) (ec76064_3062_1_778 m K) ec76064_3062_1_139 (nat_lit 2) (ec76064_3062_1_868 m K (nat_lit 1) (ec76064_3062_1_778 m K) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec76064_3062_1_917 m K))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec76064_3062_1_481 K) (ec76064_3062_1_708 m K) (ec76064_3062_1_531 m K) (ec76064_3062_1_779 m K) (ec76064_3062_1_735 m K) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.scale (ec76064_3062_1_481 K) (nat_lit 2) (ec76064_3062_1_704 m K) (ec76064_3062_1_778 m K) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec76064_3062_1_519 K (ec76064_3062_1_704 m K)) (ec76064_3062_1_778 m K) (ec76064_3062_1_795 m K) (ec76064_3062_1_489 K (ec76064_3062_1_704 m K) (ec76064_3062_1_568 K) (ec76064_3062_1_737 m K) (ec76064_3062_1_795 m K) (ec76064_3062_1_491 K) (ec76064_3062_1_706 m K) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec76064_3062_1_704 m K) (ec76064_3062_1_568 K) ec76064_3062_1_123 (ec76064_3062_1_568 K) (ec76064_3062_1_570 K))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec76064_3062_1_704 m K) (ec76064_3062_1_481 K) (ec76064_3062_1_737 m K) (ec76064_3062_1_568 K) (ec76064_3062_1_795 m K) (ec76064_3062_1_706 m K) (ec76064_3062_1_491 K) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec76064_3062_1_704 m K) ec76064_3062_1_123 (ec76064_3062_1_568 K) (ec76064_3062_1_568 K) (ec76064_3062_1_573 K))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec76064_3062_1_735 m K)) (ec76064_3062_1_866 m K)))

omit [Fintype I] in
theorem ec76064_3062_1_1014 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_3062_1_921 m K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec76064_3062_1_381 K))) ec76064_3062_1_590 :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_930 m K (ec76064_3062_1_381 K) ec76064_3062_1_590 (ec76064_3062_1_1009 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1015 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_3062_1_921 m K) (ec76064_3062_1_100 K) ec76064_3062_1_552 → @Eq.{1} Real (ec76064_3062_1_381 K) (ec76064_3062_1_100 K) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_921 m K) (Nat.add ec76064_3062_1_595 ec76064_3062_1_552) Bool.false :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_933 m K (ec76064_3062_1_381 K) (ec76064_3062_1_100 K) ec76064_3062_1_595 ec76064_3062_1_552 (ec76064_3062_1_1010 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1017 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14224) ec76064_3062_1_484 (ec76064_3062_1_919 m K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec76064_3062_1_404 K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_3062_1_484 ec76064_3062_1_321) :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_923 m K ec76064_3062_1_321 (ec76064_3062_1_404 K) (ec76064_3062_1_847 m K) (ec76064_3062_1_1008 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1018 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14224) ec76064_3062_1_484 (ec76064_3062_1_919 m K)) (ec76064_3062_1_404 K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_3062_1_484 ec76064_3062_1_321) :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_922 m K ec76064_3062_1_321 (ec76064_3062_1_404 K) (ec76064_3062_1_847 m K) (ec76064_3062_1_1008 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1023 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_3062_1_921 m K) (ec76064_3062_1_404 K) ec76064_3062_1_583 → @Eq.{1} Real (ec76064_3062_1_404 K) (ec76064_3062_1_399 K) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_921 m K) (Nat.add ec76064_3062_1_590 ec76064_3062_1_583) Bool.false :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_931 m K (ec76064_3062_1_399 K) (ec76064_3062_1_404 K) ec76064_3062_1_590 ec76064_3062_1_583 (ec76064_3062_1_1014 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1025 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14224) ec76064_3062_1_484 (ec76064_3062_1_919 m K)) (ec76064_3062_1_69 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_3062_1_484 ec76064_3062_1_302) :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_922 m K ec76064_3062_1_302 (ec76064_3062_1_69 m) (ec76064_3062_1_838 m K) (ec76064_3062_1_1016 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1026 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14224) ec76064_3062_1_484 (ec76064_3062_1_919 m K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec76064_3062_1_69 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_3062_1_484 ec76064_3062_1_302) :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_923 m K ec76064_3062_1_302 (ec76064_3062_1_69 m) (ec76064_3062_1_838 m K) (ec76064_3062_1_1016 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1031 :
    ∀ (m : Nat) (K : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K → @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 20) (instOfNatNat (nat_lit 20))))) (@Nat.cast.{0} Real Real.instNatCast m) → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec76064_3062_1_778 m K) :=
  fun (m : Nat) (K : Real) (hK : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K) (hm : @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 20) (instOfNatNat (nat_lit 20))))) (@Nat.cast.{0} Real Real.instNatCast m)) ↦ ec76064_3062_1_163 (ec76064_3062_1_859 m K) ec76064_3062_1_461 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec76064_3062_1_778 m K) (nat_lit 0) ec76064_3062_1_142 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec76064_3062_1_867 m K)) (ec76064_3062_1_865 m K (nat_lit 1) (ec76064_3062_1_778 m K) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec76064_3062_1_917 m K)) (nat_lit 1) (@Eq.refl.{1} Bool Bool.true) (ec76064_3062_1_1013 m K hK hm)

omit [Fintype I] in
theorem ec76064_3062_1_1037 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_3062_1_921 m K) ec76064_3062_1_81 ec76064_3062_1_688 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_3062_1_921 m K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec76064_3062_1_69 m) ec76064_3062_1_81) (Nat.add ec76064_3062_1_575 ec76064_3062_1_688) :=
  fun (m : Nat) (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec76064_3062_1_921 m K) (ec76064_3062_1_69 m) ec76064_3062_1_81 ec76064_3062_1_575 ec76064_3062_1_688 (ec76064_3062_1_1025 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1038 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_3062_1_921 m K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec76064_3062_1_404 K)) ec76064_3062_1_584 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_3062_1_921 m K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec76064_3062_1_69 m) (ec76064_3062_1_404 K))) (Nat.add ec76064_3062_1_574 ec76064_3062_1_584) :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_932 m K (ec76064_3062_1_69 m) (ec76064_3062_1_404 K) ec76064_3062_1_574 ec76064_3062_1_584 (ec76064_3062_1_1026 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1039 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14224) ec76064_3062_1_484 (ec76064_3062_1_919 m K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec76064_3062_1_542 m K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_3062_1_484 ec76064_3062_1_257) :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_923 m K ec76064_3062_1_257 (ec76064_3062_1_542 m K) (ec76064_3062_1_774 K) (ec76064_3062_1_1027 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1040 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14224) ec76064_3062_1_484 (ec76064_3062_1_919 m K)) (ec76064_3062_1_542 m K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_3062_1_484 ec76064_3062_1_257) :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_922 m K ec76064_3062_1_257 (ec76064_3062_1_542 m K) (ec76064_3062_1_774 K) (ec76064_3062_1_1027 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1043 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14224) ec76064_3062_1_484 (ec76064_3062_1_919 m K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec76064_3062_1_383 K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_3062_1_484 ec76064_3062_1_210) :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_923 m K ec76064_3062_1_210 (ec76064_3062_1_383 K) (ec76064_3062_1_713 K) (ec76064_3062_1_1041 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1045 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_3062_1_921 m K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec76064_3062_1_78) ec76064_3062_1_691 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_3062_1_921 m K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec76064_3062_1_542 m K) ec76064_3062_1_78)) (Nat.add ec76064_3062_1_556 ec76064_3062_1_691) :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_932 m K (ec76064_3062_1_542 m K) ec76064_3062_1_78 ec76064_3062_1_556 ec76064_3062_1_691 (ec76064_3062_1_1039 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1049 :
    ∀ (m : Nat) (K : Real), @Eq.{1} Real ec76064_3062_1_74 ec76064_3062_1_248 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_921 m K) (Nat.add ec76064_3062_1_812 ec76064_3062_1_678) Bool.false :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_931 m K ec76064_3062_1_248 ec76064_3062_1_74 ec76064_3062_1_812 ec76064_3062_1_678 (ec76064_3062_1_932 m K ec76064_3062_1_134 ec76064_3062_1_75 ec76064_3062_1_694 ec76064_3062_1_697 (ec76064_3062_1_928 m K ec76064_3062_1_81 ec76064_3062_1_686 (nat_lit 1) (ec76064_3062_1_923 m K ec76064_3062_1_452 ec76064_3062_1_81 (ec76064_3062_1_911 m K) (ec76064_3062_1_978 m K))) (ec76064_3062_1_923 m K ec76064_3062_1_480 ec76064_3062_1_75 (ec76064_3062_1_916 m K) (ec76064_3062_1_925 m K))) (ec76064_3062_1_922 m K ec76064_3062_1_435 ec76064_3062_1_74 (ec76064_3062_1_908 m K) (ec76064_3062_1_986 m K))

omit [Fintype I] in
theorem ec76064_3062_1_1050 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_921 m K) (Nat.add ec76064_3062_1_812 ec76064_3062_1_678) Bool.false :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_1049 m K ec76064_3062_1_287

omit [Fintype I] in
theorem ec76064_3062_1_1051 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14224) ec76064_3062_1_484 (ec76064_3062_1_919 m K)) (ec76064_3062_1_40 K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_3062_1_484 ec76064_3062_1_149) :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_922 m K ec76064_3062_1_149 (ec76064_3062_1_40 K) (ec76064_3062_1_683 K) (ec76064_3062_1_1042 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1052 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14224) ec76064_3062_1_484 (ec76064_3062_1_919 m K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec76064_3062_1_40 K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_3062_1_484 ec76064_3062_1_149) :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_923 m K ec76064_3062_1_149 (ec76064_3062_1_40 K) (ec76064_3062_1_683 K) (ec76064_3062_1_1042 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1054 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_3062_1_921 m K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec76064_3062_1_40 K)) ec76064_3062_1_543 → @Eq.{1} Real (ec76064_3062_1_383 K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec76064_3062_1_40 K)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_921 m K) (Nat.add ec76064_3062_1_548 ec76064_3062_1_543) Bool.false :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_933 m K (ec76064_3062_1_383 K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec76064_3062_1_40 K)) ec76064_3062_1_548 ec76064_3062_1_543 (ec76064_3062_1_1043 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1056 :
    ∀ (m : Nat) (K : Real), @Eq.{1} Real ec76064_3062_1_389 ec76064_3062_1_74 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_921 m K) (Nat.add ec76064_3062_1_682 ec76064_3062_1_648) Bool.false :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_931 m K ec76064_3062_1_74 ec76064_3062_1_389 ec76064_3062_1_682 ec76064_3062_1_648 (ec76064_3062_1_923 m K ec76064_3062_1_435 ec76064_3062_1_74 (ec76064_3062_1_908 m K) (ec76064_3062_1_986 m K)) (ec76064_3062_1_922 m K ec76064_3062_1_391 ec76064_3062_1_389 (ec76064_3062_1_893 m K) (ec76064_3062_1_991 m K))

omit [Fintype I] in
theorem ec76064_3062_1_1057 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_921 m K) (Nat.add ec76064_3062_1_682 ec76064_3062_1_648) Bool.false :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_1056 m K ec76064_3062_1_429

omit [Fintype I] in
theorem ec76064_3062_1_1059 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_921 m K) (Nat.mul (Nat.succ (nat_lit 255)) ec76064_3062_1_858) Bool.false :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_929 m K ec76064_3062_1_858 Bool.false (nat_lit 255) (ec76064_3062_1_1050 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1061 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_3062_1_921 m K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec76064_3062_1_40 K)) (Nat.mul (nat_lit 4) ec76064_3062_1_537) :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_939 m K (nat_lit 4) (ec76064_3062_1_1051 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1062 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_3062_1_921 m K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 20) (ec76064_3062_1_40 K))) (Nat.mul (nat_lit 20) ec76064_3062_1_535) :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_928 m K (ec76064_3062_1_40 K) ec76064_3062_1_535 (nat_lit 20) (ec76064_3062_1_1052 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1063 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_3062_1_921 m K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec76064_3062_1_40 K)) (Nat.mul (nat_lit 8) ec76064_3062_1_537) :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_939 m K (nat_lit 8) (ec76064_3062_1_1051 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1064 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14224) ec76064_3062_1_484 (ec76064_3062_1_919 m K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec76064_3062_1_379 K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_3062_1_484 ec76064_3062_1_98) :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_923 m K ec76064_3062_1_98 (ec76064_3062_1_379 K) ec76064_3062_1_497 (ec76064_3062_1_1053 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1065 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14224) ec76064_3062_1_484 (ec76064_3062_1_919 m K)) (ec76064_3062_1_379 K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_3062_1_484 ec76064_3062_1_98) :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_922 m K ec76064_3062_1_98 (ec76064_3062_1_379 K) ec76064_3062_1_497 (ec76064_3062_1_1053 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1075 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_921 m K) (Nat.mul (Nat.succ (nat_lit 255)) ec76064_3062_1_791) Bool.false :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_929 m K ec76064_3062_1_791 Bool.false (nat_lit 255) (ec76064_3062_1_1057 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1076 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14224) ec76064_3062_1_484 (ec76064_3062_1_919 m K)) ec76064_3062_1_393 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_3062_1_484 ec76064_3062_1_46) :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_922 m K ec76064_3062_1_46 ec76064_3062_1_393 ec76064_3062_1_259 (ec76064_3062_1_1066 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1078 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14224) ec76064_3062_1_484 (ec76064_3062_1_919 m K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec76064_3062_1_393) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_3062_1_484 ec76064_3062_1_46) :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_923 m K ec76064_3062_1_46 ec76064_3062_1_393 ec76064_3062_1_259 (ec76064_3062_1_1066 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1079 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_3062_1_921 m K) (ec76064_3062_1_379 K) ec76064_3062_1_516 → @Eq.{1} Real (ec76064_3062_1_379 K) (ec76064_3062_1_117 K) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_921 m K) (Nat.add ec76064_3062_1_549 ec76064_3062_1_516) Bool.false :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_931 m K (ec76064_3062_1_117 K) (ec76064_3062_1_379 K) ec76064_3062_1_549 ec76064_3062_1_516 (ec76064_3062_1_1062 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1080 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_921 m K) ec76064_3062_1_775 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_921 m K) (Nat.add ec76064_3062_1_861 ec76064_3062_1_775) (Bool.or Bool.false Bool.false) :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_927 m K ec76064_3062_1_861 ec76064_3062_1_775 Bool.false Bool.false (ec76064_3062_1_1059 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1081 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_3062_1_921 m K) (ec76064_3062_1_456 m) ec76064_3062_1_664 → @LE.le.{0} Real Real.instLE (ec76064_3062_1_379 K) (ec76064_3062_1_456 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_921 m K) (Nat.add ec76064_3062_1_517 ec76064_3062_1_664) Bool.false :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_935 m K (ec76064_3062_1_379 K) (ec76064_3062_1_456 m) ec76064_3062_1_517 ec76064_3062_1_664 (ec76064_3062_1_1064 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1096 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14224) ec76064_3062_1_484 (ec76064_3062_1_919 m K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec76064_3062_1_123) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_3062_1_484 (nat_lit 1)) :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_923 m K (nat_lit 1) ec76064_3062_1_123 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 14224)) (ec76064_3062_1_1077 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1098 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_3062_1_921 m K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec76064_3062_1_393)) (Nat.mul (nat_lit 594) ec76064_3062_1_509) :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_928 m K ec76064_3062_1_393 ec76064_3062_1_509 (nat_lit 594) (ec76064_3062_1_1078 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1099 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_3062_1_921 m K) ec76064_3062_1_81 ec76064_3062_1_688 → @Eq.{1} Real ec76064_3062_1_81 ec76064_3062_1_393 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_921 m K) (Nat.add ec76064_3062_1_509 ec76064_3062_1_688) Bool.false :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_931 m K ec76064_3062_1_393 ec76064_3062_1_81 ec76064_3062_1_509 ec76064_3062_1_688 (ec76064_3062_1_1078 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1101 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_3062_1_921 m K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec76064_3062_1_542 m K) ec76064_3062_1_78)) (Nat.add ec76064_3062_1_556 ec76064_3062_1_691) :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_1045 m K (ec76064_3062_1_923 m K ec76064_3062_1_463 ec76064_3062_1_78 (ec76064_3062_1_914 m K) (ec76064_3062_1_974 m K))

omit [Fintype I] in
theorem ec76064_3062_1_1106 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_3062_1_921 m K) ec76064_3062_1_393 ec76064_3062_1_508 → @Eq.{1} Real ec76064_3062_1_393 ec76064_3062_1_123 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_921 m K) (Nat.add ec76064_3062_1_496 ec76064_3062_1_508) Bool.false :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_931 m K ec76064_3062_1_123 ec76064_3062_1_393 ec76064_3062_1_496 ec76064_3062_1_508 (ec76064_3062_1_1096 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1107 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_3062_1_921 m K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec76064_3062_1_69 m) ec76064_3062_1_81) (Nat.add ec76064_3062_1_575 ec76064_3062_1_688) :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_1037 m K (ec76064_3062_1_985 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1109 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_3062_1_921 m K) ec76064_3062_1_135 ec76064_3062_1_703 → @LE.le.{0} Real Real.instLE ec76064_3062_1_411 ec76064_3062_1_135 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_921 m K) (Nat.add ec76064_3062_1_520 ec76064_3062_1_703) Bool.false :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_935 m K ec76064_3062_1_411 ec76064_3062_1_135 ec76064_3062_1_520 ec76064_3062_1_703 (ec76064_3062_1_1098 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1115 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_3062_1_921 m K) (ec76064_3062_1_710 m K) ec76064_3062_1_675 → @Eq.{1} Real (ec76064_3062_1_710 m K) (ec76064_3062_1_576 m K) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_921 m K) (Nat.add ec76064_3062_1_785 ec76064_3062_1_675) Bool.false :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_931 m K (ec76064_3062_1_576 m K) (ec76064_3062_1_710 m K) ec76064_3062_1_785 ec76064_3062_1_675 (ec76064_3062_1_1101 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1129 :
    ∀ (m : Nat) (K : Real), @LE.le.{0} Real Real.instLE ec76064_3062_1_411 ec76064_3062_1_135 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_921 m K) (Nat.add ec76064_3062_1_520 ec76064_3062_1_703) Bool.false :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_1109 m K (ec76064_3062_1_926 m K ec76064_3062_1_75 ec76064_3062_1_699 (nat_lit 256) (ec76064_3062_1_922 m K ec76064_3062_1_480 ec76064_3062_1_75 (ec76064_3062_1_916 m K) (ec76064_3062_1_925 m K)))

omit [Fintype I] in
theorem ec76064_3062_1_1130 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_921 m K) (Nat.add ec76064_3062_1_520 ec76064_3062_1_703) Bool.false :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_1129 m K ec76064_3062_1_289

omit [Fintype I] in
theorem ec76064_3062_1_1136 :
    ∀ (m : Nat) (K : Real), @Eq.{1} Real ec76064_3062_1_81 ec76064_3062_1_393 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_921 m K) (Nat.add ec76064_3062_1_509 ec76064_3062_1_688) Bool.false :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_1099 m K (ec76064_3062_1_985 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1137 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_921 m K) (Nat.add ec76064_3062_1_509 ec76064_3062_1_688) Bool.false :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_1136 m K (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true)

omit [Fintype I] in
theorem ec76064_3062_1_1138 :
    ∀ (m : Nat) (K : Real), @LT.lt.{0} Real Real.instLT (ec76064_3062_1_710 m K) (ec76064_3062_1_383 K) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_921 m K) (Nat.add ec76064_3062_1_676 ec76064_3062_1_546) Bool.true :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_936 m K (ec76064_3062_1_710 m K) (ec76064_3062_1_383 K) ec76064_3062_1_676 ec76064_3062_1_546 (ec76064_3062_1_923 m K ec76064_3062_1_420 (ec76064_3062_1_710 m K) (ec76064_3062_1_903 m K) (ec76064_3062_1_987 m K)) (ec76064_3062_1_1044 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1144 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_921 m K) (Nat.mul (Nat.succ (nat_lit 191)) ec76064_3062_1_767) Bool.false :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_929 m K ec76064_3062_1_767 Bool.false (nat_lit 191) (ec76064_3062_1_1137 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1162 :
    ∀ (m : Nat) (K : Real), @Eq.{1} Real (ec76064_3062_1_404 K) (ec76064_3062_1_399 K) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_921 m K) (Nat.add ec76064_3062_1_590 ec76064_3062_1_583) Bool.false :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_1023 m K (ec76064_3062_1_1018 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1163 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_921 m K) (Nat.add ec76064_3062_1_590 ec76064_3062_1_583) Bool.false :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_1162 m K (ec76064_3062_1_387 K)

omit [Fintype I] in
theorem ec76064_3062_1_1164 :
    ∀ (m : Nat) (K : Real), @Eq.{1} Real (ec76064_3062_1_542 m K) (ec76064_3062_1_470 m K) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_921 m K) (Nat.add ec76064_3062_1_604 ec76064_3062_1_562) Bool.false :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_1007 m K (ec76064_3062_1_1040 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1165 :
    ∀ (m : Nat) (K : Real), @LE.le.{0} Real Real.instLE (ec76064_3062_1_379 K) (ec76064_3062_1_456 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_921 m K) (Nat.add ec76064_3062_1_517 ec76064_3062_1_664) Bool.false :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_1081 m K (ec76064_3062_1_922 m K ec76064_3062_1_410 (ec76064_3062_1_456 m) (ec76064_3062_1_899 m K) (ec76064_3062_1_989 m K))

omit [Fintype I] in
theorem ec76064_3062_1_1168 :
    ∀ (m : Nat) (K : Real), @LE.le.{0} Real Real.instLE ec76064_3062_1_389 (ec76064_3062_1_40 K) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_921 m K) (Nat.add ec76064_3062_1_641 ec76064_3062_1_537) Bool.false :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_995 m K (ec76064_3062_1_1051 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1174 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_921 m K) (Nat.mul (Nat.succ (nat_lit 31)) ec76064_3062_1_766) Bool.false :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_929 m K ec76064_3062_1_766 Bool.false (nat_lit 31) (ec76064_3062_1_1163 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1176 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_3062_1_921 m K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec76064_3062_1_69 m) (ec76064_3062_1_404 K))) (Nat.add ec76064_3062_1_574 ec76064_3062_1_584) :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_1038 m K (ec76064_3062_1_1017 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1178 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_921 m K) (Nat.add ec76064_3062_1_604 ec76064_3062_1_562) Bool.false :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_1164 m K (ec76064_3062_1_966 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1179 :
    ∀ (m : Nat) (K : Real), @Eq.{1} Real (ec76064_3062_1_710 m K) (ec76064_3062_1_576 m K) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_921 m K) (Nat.add ec76064_3062_1_785 ec76064_3062_1_675) Bool.false :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_1115 m K (ec76064_3062_1_922 m K ec76064_3062_1_420 (ec76064_3062_1_710 m K) (ec76064_3062_1_903 m K) (ec76064_3062_1_987 m K))

omit [Fintype I] in
theorem ec76064_3062_1_1185 :
    ∀ (m : Nat) (K : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K → @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 20) (instOfNatNat (nat_lit 20))))) (@Nat.cast.{0} Real Real.instNatCast m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_921 m K) (Nat.add ec76064_3062_1_517 ec76064_3062_1_664) Bool.false :=
  fun (m : Nat) (K : Real) (hK : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K) (hm : @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 20) (instOfNatNat (nat_lit 20))))) (@Nat.cast.{0} Real Real.instNatCast m)) ↦ ec76064_3062_1_1165 m K (ec76064_3062_1_972 m K hK hm)

omit [Fintype I] in
theorem ec76064_3062_1_1186 :
    ∀ (m : Nat) (K : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_921 m K) (Nat.add ec76064_3062_1_641 ec76064_3062_1_537) Bool.false :=
  fun (m : Nat) (K : Real) (hK : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K) ↦ ec76064_3062_1_1168 m K (ec76064_3062_1_964 K hK)

omit [Fintype I] in
theorem ec76064_3062_1_1187 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_3062_1_921 m K) (ec76064_3062_1_470 m K) ec76064_3062_1_609 → @Eq.{1} Real (ec76064_3062_1_470 m K) (ec76064_3062_1_449 m K) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_921 m K) (Nat.add ec76064_3062_1_756 ec76064_3062_1_609) Bool.false :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_931 m K (ec76064_3062_1_449 m K) (ec76064_3062_1_470 m K) ec76064_3062_1_756 ec76064_3062_1_609 (ec76064_3062_1_1176 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1189 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_921 m K) (Nat.mul (Nat.succ (nat_lit 31)) ec76064_3062_1_763) Bool.false :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_929 m K ec76064_3062_1_763 Bool.false (nat_lit 31) (ec76064_3062_1_1178 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1195 :
    ∀ (m : Nat) (K : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K → @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 20) (instOfNatNat (nat_lit 20))))) (@Nat.cast.{0} Real Real.instNatCast m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_921 m K) (Nat.mul (Nat.succ (nat_lit 31)) ec76064_3062_1_754) Bool.false :=
  fun (m : Nat) (K : Real) (hK : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K) (hm : @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 20) (instOfNatNat (nat_lit 20))))) (@Nat.cast.{0} Real Real.instNatCast m)) ↦ ec76064_3062_1_929 m K ec76064_3062_1_754 Bool.false (nat_lit 31) (ec76064_3062_1_1185 m K hK hm)

omit [Fintype I] in
theorem ec76064_3062_1_1197 :
    ∀ (m : Nat) (K : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_921 m K) (Nat.mul (Nat.succ (nat_lit 255)) ec76064_3062_1_755) Bool.false :=
  fun (m : Nat) (K : Real) (hK : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K) ↦ ec76064_3062_1_929 m K ec76064_3062_1_755 Bool.false (nat_lit 255) (ec76064_3062_1_1186 m K hK)

omit [Fintype I] in
theorem ec76064_3062_1_1198 :
    ∀ (m : Nat) (K : Real), @Eq.{1} Real (ec76064_3062_1_456 m) (ec76064_3062_1_213 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_921 m K) (Nat.add ec76064_3062_1_661 ec76064_3062_1_784) Bool.false :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_933 m K (ec76064_3062_1_456 m) (ec76064_3062_1_213 m) ec76064_3062_1_661 ec76064_3062_1_784 (ec76064_3062_1_923 m K ec76064_3062_1_410 (ec76064_3062_1_456 m) (ec76064_3062_1_899 m K) (ec76064_3062_1_989 m K)) (ec76064_3062_1_1107 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1200 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_921 m K) ec76064_3062_1_794 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_921 m K) (Nat.add ec76064_3062_1_771 ec76064_3062_1_794) (Bool.or Bool.false Bool.false) :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_927 m K ec76064_3062_1_771 ec76064_3062_1_794 Bool.false Bool.false (ec76064_3062_1_1189 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1202 :
    ∀ (m : Nat) (K : Real), @Eq.{1} Real (ec76064_3062_1_381 K) (ec76064_3062_1_100 K) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_921 m K) (Nat.add ec76064_3062_1_595 ec76064_3062_1_552) Bool.false :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_1015 m K (ec76064_3062_1_1063 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1203 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_921 m K) (Nat.add ec76064_3062_1_595 ec76064_3062_1_552) Bool.false :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_1202 m K (ec76064_3062_1_290 K)

omit [Fintype I] in
theorem ec76064_3062_1_1205 :
    ∀ (m : Nat) (K : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_921 m K) ec76064_3062_1_764 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_921 m K) (Nat.add ec76064_3062_1_765 ec76064_3062_1_764) (Bool.or Bool.false Bool.false) :=
  fun (m : Nat) (K : Real) (hK : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K) ↦ ec76064_3062_1_927 m K ec76064_3062_1_765 ec76064_3062_1_764 Bool.false Bool.false (ec76064_3062_1_1197 m K hK)

omit [Fintype I] in
theorem ec76064_3062_1_1207 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_921 m K) (Nat.mul (Nat.succ (nat_lit 31)) ec76064_3062_1_751) Bool.false :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_929 m K ec76064_3062_1_751 Bool.false (nat_lit 31) (ec76064_3062_1_1203 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1209 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_921 m K) ec76064_3062_1_877 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_921 m K) (Nat.add ec76064_3062_1_759 ec76064_3062_1_877) (Bool.or Bool.false Bool.false) :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_927 m K ec76064_3062_1_759 ec76064_3062_1_877 Bool.false Bool.false (ec76064_3062_1_1207 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1210 :
    ∀ (m : Nat) (K : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K → @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 20) (instOfNatNat (nat_lit 20))))) (@Nat.cast.{0} Real Real.instNatCast m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_921 m K) (Nat.add ec76064_3062_1_661 ec76064_3062_1_784) Bool.false :=
  fun (m : Nat) (K : Real) (hK : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K) (hm : @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 20) (instOfNatNat (nat_lit 20))))) (@Nat.cast.{0} Real Real.instNatCast m)) ↦ ec76064_3062_1_1198 m K (ec76064_3062_1_977 m K hK hm)

omit [Fintype I] in
theorem ec76064_3062_1_1211 :
    ∀ (m : Nat) (K : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K → @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 20) (instOfNatNat (nat_lit 20))))) (@Nat.cast.{0} Real Real.instNatCast m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_921 m K) (Nat.add ec76064_3062_1_785 ec76064_3062_1_675) Bool.false :=
  fun (m : Nat) (K : Real) (hK : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K) (hm : @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 20) (instOfNatNat (nat_lit 20))))) (@Nat.cast.{0} Real Real.instNatCast m)) ↦ ec76064_3062_1_1179 m K (ec76064_3062_1_982 m K hK hm)

omit [Fintype I] in
theorem ec76064_3062_1_1212 :
    ∀ (m : Nat) (K : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K → @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 20) (instOfNatNat (nat_lit 20))))) (@Nat.cast.{0} Real Real.instNatCast m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_921 m K) (Nat.mul (Nat.succ (nat_lit 31)) ec76064_3062_1_841) Bool.false :=
  fun (m : Nat) (K : Real) (hK : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K) (hm : @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 20) (instOfNatNat (nat_lit 20))))) (@Nat.cast.{0} Real Real.instNatCast m)) ↦ ec76064_3062_1_929 m K ec76064_3062_1_841 Bool.false (nat_lit 31) (ec76064_3062_1_1210 m K hK hm)

omit [Fintype I] in
theorem ec76064_3062_1_1214 :
    ∀ (m : Nat) (K : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K → @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 20) (instOfNatNat (nat_lit 20))))) (@Nat.cast.{0} Real Real.instNatCast m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_921 m K) (Nat.mul (Nat.succ (nat_lit 31)) ec76064_3062_1_842) Bool.false :=
  fun (m : Nat) (K : Real) (hK : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K) (hm : @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 20) (instOfNatNat (nat_lit 20))))) (@Nat.cast.{0} Real Real.instNatCast m)) ↦ ec76064_3062_1_929 m K ec76064_3062_1_842 Bool.false (nat_lit 31) (ec76064_3062_1_1211 m K hK hm)

omit [Fintype I] in
theorem ec76064_3062_1_1215 :
    ∀ (m : Nat) (K : Real), @Eq.{1} Real (ec76064_3062_1_383 K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec76064_3062_1_40 K)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_921 m K) (Nat.add ec76064_3062_1_548 ec76064_3062_1_543) Bool.false :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_1054 m K (ec76064_3062_1_1061 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1216 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_921 m K) (Nat.add ec76064_3062_1_548 ec76064_3062_1_543) Bool.false :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_1215 m K (ec76064_3062_1_37 K ec76064_3062_1_92 (@Eq.refl.{1} Bool Bool.true)).2.2.1

omit [Fintype I] in
theorem ec76064_3062_1_1217 :
    ∀ (m : Nat) (K : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K → @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 20) (instOfNatNat (nat_lit 20))))) (@Nat.cast.{0} Real Real.instNatCast m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_921 m K) ec76064_3062_1_845 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_921 m K) (Nat.add ec76064_3062_1_844 ec76064_3062_1_845) (Bool.or Bool.false Bool.false) :=
  fun (m : Nat) (K : Real) (hK : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K) (hm : @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 20) (instOfNatNat (nat_lit 20))))) (@Nat.cast.{0} Real Real.instNatCast m)) ↦ ec76064_3062_1_927 m K ec76064_3062_1_844 ec76064_3062_1_845 Bool.false Bool.false (ec76064_3062_1_1212 m K hK hm)

omit [Fintype I] in
theorem ec76064_3062_1_1218 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_921 m K) (Nat.mul (Nat.succ (nat_lit 31)) ec76064_3062_1_745) Bool.false :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_929 m K ec76064_3062_1_745 Bool.false (nat_lit 31) (ec76064_3062_1_1216 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1219 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_921 m K) (Nat.add ec76064_3062_1_809 ec76064_3062_1_782) (Bool.or Bool.false Bool.false) :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_1011 m K (ec76064_3062_1_1130 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1220 :
    ∀ (m : Nat) (K : Real), @Eq.{1} Real (ec76064_3062_1_379 K) (ec76064_3062_1_117 K) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_921 m K) (Nat.add ec76064_3062_1_549 ec76064_3062_1_516) Bool.false :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_1079 m K (ec76064_3062_1_1065 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1221 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_921 m K) (Nat.add ec76064_3062_1_549 ec76064_3062_1_516) Bool.false :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_1220 m K (ec76064_3062_1_291 K)

omit [Fintype I] in
theorem ec76064_3062_1_1222 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_921 m K) ec76064_3062_1_776 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_921 m K) (Nat.add ec76064_3062_1_749 ec76064_3062_1_776) (Bool.or Bool.false Bool.false) :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_927 m K ec76064_3062_1_749 ec76064_3062_1_776 Bool.false Bool.false (ec76064_3062_1_1218 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1223 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_921 m K) (Nat.mul (Nat.succ (nat_lit 31)) ec76064_3062_1_738) Bool.false :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_929 m K ec76064_3062_1_738 Bool.false (nat_lit 31) (ec76064_3062_1_1221 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1224 :
    ∀ (m : Nat) (K : Real), @Eq.{1} Real ec76064_3062_1_393 ec76064_3062_1_123 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_921 m K) (Nat.add ec76064_3062_1_496 ec76064_3062_1_508) Bool.false :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_1106 m K (ec76064_3062_1_1076 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1225 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_921 m K) (Nat.add ec76064_3062_1_496 ec76064_3062_1_508) Bool.false :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_1224 m K ec76064_3062_1_471

omit [Fintype I] in
theorem ec76064_3062_1_1226 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_921 m K) (Nat.mul (Nat.succ (nat_lit 785)) ec76064_3062_1_718) Bool.false :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_929 m K ec76064_3062_1_718 Bool.false (nat_lit 785) (ec76064_3062_1_1225 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1228 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_921 m K) ec76064_3062_1_740 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_921 m K) (Nat.add ec76064_3062_1_732 ec76064_3062_1_740) (Bool.or Bool.false Bool.false) :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_927 m K ec76064_3062_1_732 ec76064_3062_1_740 Bool.false Bool.false (ec76064_3062_1_1226 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1229 :
    ∀ (m : Nat) (K : Real), @Eq.{1} Real (ec76064_3062_1_470 m K) (ec76064_3062_1_449 m K) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_921 m K) (Nat.add ec76064_3062_1_756 ec76064_3062_1_609) Bool.false :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_1187 m K (ec76064_3062_1_999 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1234 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_921 m K) (Nat.add ec76064_3062_1_861 ec76064_3062_1_775) (Bool.or Bool.false Bool.false) :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_1080 m K (ec76064_3062_1_1144 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1237 :
    ∀ (m : Nat) (K : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K → @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 20) (instOfNatNat (nat_lit 20))))) (@Nat.cast.{0} Real Real.instNatCast m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_921 m K) (Nat.add ec76064_3062_1_756 ec76064_3062_1_609) Bool.false :=
  fun (m : Nat) (K : Real) (hK : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K) (hm : @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 20) (instOfNatNat (nat_lit 20))))) (@Nat.cast.{0} Real Real.instNatCast m)) ↦ ec76064_3062_1_1229 m K (ec76064_3062_1_980 m K hK hm)

omit [Fintype I] in
theorem ec76064_3062_1_1238 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_921 m K) ec76064_3062_1_883 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_921 m K) (Nat.add ec76064_3062_1_892 ec76064_3062_1_883) (Bool.or Bool.false Bool.false) :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_927 m K ec76064_3062_1_892 ec76064_3062_1_883 Bool.false Bool.false (ec76064_3062_1_1234 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1239 :
    ∀ (m : Nat) (K : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K → @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 20) (instOfNatNat (nat_lit 20))))) (@Nat.cast.{0} Real Real.instNatCast m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_921 m K) (Nat.mul (Nat.succ (nat_lit 31)) ec76064_3062_1_830) Bool.false :=
  fun (m : Nat) (K : Real) (hK : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K) (hm : @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 20) (instOfNatNat (nat_lit 20))))) (@Nat.cast.{0} Real Real.instNatCast m)) ↦ ec76064_3062_1_929 m K ec76064_3062_1_830 Bool.false (nat_lit 31) (ec76064_3062_1_1237 m K hK hm)

omit [Fintype I] in
theorem ec76064_3062_1_1246 :
    ∀ (m : Nat) (K : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K → @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 20) (instOfNatNat (nat_lit 20))))) (@Nat.cast.{0} Real Real.instNatCast m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_921 m K) ec76064_3062_1_898 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_921 m K) (Nat.add ec76064_3062_1_835 ec76064_3062_1_898) (Bool.or Bool.false Bool.false) :=
  fun (m : Nat) (K : Real) (hK : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K) (hm : @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 20) (instOfNatNat (nat_lit 20))))) (@Nat.cast.{0} Real Real.instNatCast m)) ↦ ec76064_3062_1_927 m K ec76064_3062_1_835 ec76064_3062_1_898 Bool.false Bool.false (ec76064_3062_1_1239 m K hK hm)

omit [Fintype I] in
theorem ec76064_3062_1_1247 :
    ∀ (m : Nat) (K : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_950 m K) (Nat.add ec76064_3062_1_547 ec76064_3062_1_635) Bool.false :=
  fun (m : Nat) (K : Real) (hK : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K) ↦ ec76064_3062_1_1241 m K (ec76064_3062_1_964 K hK)

omit [Fintype I] in
theorem ec76064_3062_1_1252 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_921 m K) (Nat.add ec76064_3062_1_771 ec76064_3062_1_794) (Bool.or Bool.false Bool.false) :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_1200 m K (ec76064_3062_1_1075 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1275 :
    ∀ (m : Nat) (K : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K → @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 20) (instOfNatNat (nat_lit 20))))) (@Nat.cast.{0} Real Real.instNatCast m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_921 m K) (Nat.add ec76064_3062_1_765 ec76064_3062_1_764) (Bool.or Bool.false Bool.false) :=
  fun (m : Nat) (K : Real) (hK : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K) (hm : @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 20) (instOfNatNat (nat_lit 20))))) (@Nat.cast.{0} Real Real.instNatCast m)) ↦ ec76064_3062_1_1205 m K hK (ec76064_3062_1_1195 m K hK hm)

omit [Fintype I] in
theorem ec76064_3062_1_1277 :
    ∀ (m : Nat) (K : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K → @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 20) (instOfNatNat (nat_lit 20))))) (@Nat.cast.{0} Real Real.instNatCast m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_921 m K) ec76064_3062_1_909 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_921 m K) (Nat.add ec76064_3062_1_863 ec76064_3062_1_909) (Bool.or Bool.false Bool.false) :=
  fun (m : Nat) (K : Real) (hK : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K) (hm : @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 20) (instOfNatNat (nat_lit 20))))) (@Nat.cast.{0} Real Real.instNatCast m)) ↦ ec76064_3062_1_927 m K ec76064_3062_1_863 ec76064_3062_1_909 Bool.false Bool.false (ec76064_3062_1_1275 m K hK hm)

omit [Fintype I] in
theorem ec76064_3062_1_1278 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_921 m K) (Nat.add ec76064_3062_1_749 ec76064_3062_1_776) (Bool.or Bool.false Bool.false) :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_1222 m K (ec76064_3062_1_1174 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1279 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_921 m K) ec76064_3062_1_896 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_921 m K) (Nat.add ec76064_3062_1_860 ec76064_3062_1_896) (Bool.or Bool.false Bool.false) :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_927 m K ec76064_3062_1_860 ec76064_3062_1_896 Bool.false Bool.false (ec76064_3062_1_1278 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1283 :
    ∀ (m : Nat) (K : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K → @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 20) (instOfNatNat (nat_lit 20))))) (@Nat.cast.{0} Real Real.instNatCast m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_921 m K) (Nat.add ec76064_3062_1_844 ec76064_3062_1_845) (Bool.or Bool.false Bool.false) :=
  fun (m : Nat) (K : Real) (hK : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K) (hm : @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 20) (instOfNatNat (nat_lit 20))))) (@Nat.cast.{0} Real Real.instNatCast m)) ↦ ec76064_3062_1_1217 m K hK hm (ec76064_3062_1_1214 m K hK hm)

omit [Fintype I] in
theorem ec76064_3062_1_1286 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_921 m K) (Nat.add ec76064_3062_1_732 ec76064_3062_1_740) (Bool.or Bool.false Bool.false) :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_1228 m K (ec76064_3062_1_1223 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1288 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_921 m K) (Nat.add ec76064_3062_1_892 ec76064_3062_1_883) (Bool.or Bool.false Bool.false) :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_1238 m K (ec76064_3062_1_1219 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1290 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_921 m K) (Nat.add ec76064_3062_1_759 ec76064_3062_1_877) (Bool.or Bool.false Bool.false) :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_1209 m K (ec76064_3062_1_1252 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1292 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_921 m K) ec76064_3062_1_938 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_921 m K) (Nat.add ec76064_3062_1_912 ec76064_3062_1_938) (Bool.or Bool.false Bool.false) :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_927 m K ec76064_3062_1_912 ec76064_3062_1_938 Bool.false Bool.false (ec76064_3062_1_1288 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1297 :
    ∀ (m : Nat) (K : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K → @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 20) (instOfNatNat (nat_lit 20))))) (@Nat.cast.{0} Real Real.instNatCast m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_921 m K) (Nat.add ec76064_3062_1_835 ec76064_3062_1_898) (Bool.or Bool.false Bool.false) :=
  fun (m : Nat) (K : Real) (hK : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K) (hm : @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 20) (instOfNatNat (nat_lit 20))))) (@Nat.cast.{0} Real Real.instNatCast m)) ↦ ec76064_3062_1_1246 m K hK hm (ec76064_3062_1_1283 m K hK hm)

omit [Fintype I] in
theorem ec76064_3062_1_1300 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_921 m K) (Nat.add ec76064_3062_1_860 ec76064_3062_1_896) (Bool.or Bool.false Bool.false) :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_1279 m K (ec76064_3062_1_1290 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1302 :
    ∀ (m : Nat) (K : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K → @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 20) (instOfNatNat (nat_lit 20))))) (@Nat.cast.{0} Real Real.instNatCast m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_921 m K) (Nat.add ec76064_3062_1_863 ec76064_3062_1_909) (Bool.or Bool.false Bool.false) :=
  fun (m : Nat) (K : Real) (hK : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K) (hm : @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 20) (instOfNatNat (nat_lit 20))))) (@Nat.cast.{0} Real Real.instNatCast m)) ↦ ec76064_3062_1_1277 m K hK hm (ec76064_3062_1_1297 m K hK hm)

omit [Fintype I] in
theorem ec76064_3062_1_1307 :
    ∀ (m : Nat) (K : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K → @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 20) (instOfNatNat (nat_lit 20))))) (@Nat.cast.{0} Real Real.instNatCast m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_921 m K) (Nat.add ec76064_3062_1_912 ec76064_3062_1_938) (Bool.or Bool.false Bool.false) :=
  fun (m : Nat) (K : Real) (hK : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K) (hm : @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 20) (instOfNatNat (nat_lit 20))))) (@Nat.cast.{0} Real Real.instNatCast m)) ↦ ec76064_3062_1_1292 m K (ec76064_3062_1_1302 m K hK hm)

omit [Fintype I] in
theorem ec76064_3062_1_1319 :
    ∀ (m : Nat) (K : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K → @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 20) (instOfNatNat (nat_lit 20))))) (@Nat.cast.{0} Real Real.instNatCast m) → Not (@LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec76064_3062_1_363 K) (ec76064_3062_1_701 m K)) → False :=
  fun (m : Nat) (K : Real) (hK : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K) (hm : @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 20) (instOfNatNat (nat_lit 20))))) (@Nat.cast.{0} Real Real.instNatCast m)) (h : Not (@LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec76064_3062_1_363 K) (ec76064_3062_1_701 m K))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 14224) ec76064_3062_1_484 (ec76064_3062_1_919 m K) (Nat.add ec76064_3062_1_945 ec76064_3062_1_970) (ec76064_3062_1_1318 m K ec76064_3062_1_945 ec76064_3062_1_970 Bool.true Bool.false (ec76064_3062_1_1318 m K ec76064_3062_1_894 ec76064_3062_1_910 Bool.true Bool.false (ec76064_3062_1_1318 m K ec76064_3062_1_828 ec76064_3062_1_839 Bool.true Bool.false (ec76064_3062_1_1318 m K ec76064_3062_1_777 ec76064_3062_1_524 Bool.true Bool.true (ec76064_3062_1_929 m K ec76064_3062_1_773 Bool.true (nat_lit 31) (ec76064_3062_1_1138 m K (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.true (ec76064_3062_1_1312 m K) (ec76064_3062_1_363 K) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec76064_3062_1_363 K) (ec76064_3062_1_701 m K) h) (ec76064_3062_1_163 (ec76064_3062_1_792 m K) ec76064_3062_1_461 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec76064_3062_1_1312 m K) (nat_lit 0) ec76064_3062_1_142 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec76064_3062_1_1317 m K)) (ec76064_3062_1_1315 m K (nat_lit 1) (ec76064_3062_1_1312 m K) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec76064_3062_1_1314 m K)) (nat_lit 1) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec76064_3062_1_1317 m K) ec76064_3062_1_267 ec76064_3062_1_370 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec76064_3062_1_1317 m K) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec76064_3062_1_1311 m K) (nat_lit 0) ec76064_3062_1_190 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec76064_3062_1_1317 m K)) (ec76064_3062_1_1313 m K ec76064_3062_1_35 (ec76064_3062_1_1311 m K) (ec76064_3062_1_1310 m K) (ec76064_3062_1_1316 m K)) (ec76064_3062_1_981 m K hK hm)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec76064_3062_1_1317 m K) (ec76064_3062_1_1311 m K) (ec76064_3062_1_708 m K) ec76064_3062_1_202 ec76064_3062_1_183 (ec76064_3062_1_1315 m K ec76064_3062_1_35 (ec76064_3062_1_1311 m K) (ec76064_3062_1_1310 m K) (ec76064_3062_1_1316 m K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec76064_3062_1_1317 m K) (ec76064_3062_1_1312 m K) ec76064_3062_1_139 (nat_lit 2) (ec76064_3062_1_1313 m K (nat_lit 1) (ec76064_3062_1_1312 m K) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec76064_3062_1_1314 m K))) (ec76064_3062_1_866 m K))))))) (ec76064_3062_1_1124 m K)) (ec76064_3062_1_1286 m K)) (ec76064_3062_1_1300 m K)) (ec76064_3062_1_1307 m K hK hm)) (@Eq.refl.{1} Bool Bool.true)

omit [Fintype I] in
theorem ec76064_3062_1_1320 :
    ∀ (m : Nat) (K : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K → @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 20) (instOfNatNat (nat_lit 20))))) (@Nat.cast.{0} Real Real.instNatCast m) → @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec76064_3062_1_363 K) (ec76064_3062_1_701 m K) :=
  fun (m : Nat) (K : Real) (hK : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K) (hm : @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 20) (instOfNatNat (nat_lit 20))))) (@Nat.cast.{0} Real Real.instNatCast m)) ↦ @Classical.byContradiction (@LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec76064_3062_1_363 K) (ec76064_3062_1_701 m K)) (ec76064_3062_1_1319 m K hK hm)

omit [Fintype I] in
theorem ec76064_3062_1_1321 :
    ∀ (m : Nat) (K b : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K → @LE.le.{0} Real Real.instLE b (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) → @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 20) (instOfNatNat (nat_lit 20))))) (@Nat.cast.{0} Real Real.instNatCast m) → @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) b (ec76064_3062_1_701 m K) :=
  fun (m : Nat) (K b : Real) (hK : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K) (hb : @LE.le.{0} Real Real.instLE b (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) (hm : @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 20) (instOfNatNat (nat_lit 20))))) (@Nat.cast.{0} Real Real.instNatCast m)) ↦ @ec76064_3062_1_1 b (ec76064_3062_1_363 K) (ec76064_3062_1_701 m K) hb (ec76064_3062_1_1320 m K hK hm)

omit [Fintype I] in
theorem ec76064_3062_1_1322 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (m p : Nat) (K a b c : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) a → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) c → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K → @LE.le.{0} Real Real.instLE b (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) a c) (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8)))))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (@OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.bound I ec_h0) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)))) (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real Real.instSub) c a) → @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 20) (instOfNatNat (nat_lit 20))))) (@Nat.cast.{0} Real Real.instNatCast m) → @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) p → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_3062_1_474 K) (OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.oddH m)) (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))) (ec76064_3062_1_474 K)) → @OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.Concentrated I ec_h0 m p (ec76064_3062_1_551 m p) b (ec76064_3062_1_474 K) a c :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (m p : Nat) (K a b c : Real) (ha : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) a) (hc : @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) c) (hK : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K) (hb : @LE.le.{0} Real Real.instLE b (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) (hgap : @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) a c) (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8)))))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (@OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.bound I ec_h0) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)))) (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real Real.instSub) c a)) (hm : @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 20) (instOfNatNat (nat_lit 20))))) (@Nat.cast.{0} Real Real.instNatCast m)) (hp : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) p) ↦ ec76064_3062_1_1274 I ec_h0 m p K a b c ha hc hK hgap hm hp (ec76064_3062_1_1321 m K b hK hb hm)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_97 :
    Nat :=
  ec76064_4235_1_65 ec76064_4235_1_23

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_119 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9)) ec76064_4235_1_103

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_ChartCertificate
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderZ _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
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

variable {n K : ℝ} {m : ℕ} {I : Type} [Fintype I]

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_289 :
    Nat :=
  Nat.add ec70422_1120_1_230 ec70422_1120_1_240

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_290 :
    Nat :=
  ec70422_1120_1_11 ec70422_1120_1_289

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_319 :
    Nat :=
  Nat.add ec70422_1120_1_302 ec70422_1120_1_290

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_329 :
    Nat :=
  Nat.add ec70422_1120_1_319 ec70422_1120_1_311

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_351 :
    Nat :=
  Nat.add ec70422_1120_1_329 ec70422_1120_1_332

omit [Fintype I] in
theorem ec70422_1120_1_361 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1120_1_337 n) (Nat.mul (Nat.succ (nat_lit 255)) ec70422_1120_1_289) Bool.false :=
  fun (n : Real) ↦ ec70422_1120_1_340 n ec70422_1120_1_289 Bool.false (nat_lit 255) (ec70422_1120_1_342 n ec70422_1120_1_15 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec70422_1120_1_16) ec70422_1120_1_230 ec70422_1120_1_240 (ec70422_1120_1_336 n ec70422_1120_1_144 ec70422_1120_1_15 (ec70422_1120_1_328 n) (ec70422_1120_1_355 n)) (ec70422_1120_1_345 n ec70422_1120_1_16 ec70422_1120_1_232 (nat_lit 2) (ec70422_1120_1_354 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.true (nat_lit 4) (nat_lit 2) (nat_lit 2) (@Eq.refl.{1} Bool Bool.true)))

omit [Fintype I] in
theorem ec70422_1120_1_395 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1120_1_337 n) ec70422_1120_1_290 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1120_1_337 n) (Nat.add ec70422_1120_1_302 ec70422_1120_1_290) (Bool.or Bool.false Bool.false) :=
  fun (n : Real) ↦ ec70422_1120_1_346 n ec70422_1120_1_302 ec70422_1120_1_290 Bool.false Bool.false (ec70422_1120_1_385 n)

omit [Fintype I] in
theorem ec70422_1120_1_436 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1120_1_337 n) (Nat.add ec70422_1120_1_302 ec70422_1120_1_290) (Bool.or Bool.false Bool.false) :=
  fun (n : Real) ↦ ec70422_1120_1_395 n (ec70422_1120_1_361 n)

omit [Fintype I] in
theorem ec70422_1120_1_438 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1120_1_337 n) ec70422_1120_1_311 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1120_1_337 n) (Nat.add ec70422_1120_1_319 ec70422_1120_1_311) (Bool.or Bool.false Bool.false) :=
  fun (n : Real) ↦ ec70422_1120_1_346 n ec70422_1120_1_319 ec70422_1120_1_311 Bool.false Bool.false (ec70422_1120_1_436 n)

omit [Fintype I] in
theorem ec70422_1120_1_467 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1120_1_337 n) (Nat.add ec70422_1120_1_319 ec70422_1120_1_311) (Bool.or Bool.false Bool.false) :=
  fun (n : Real) ↦ ec70422_1120_1_438 n (ec70422_1120_1_456 n)

omit [Fintype I] in
theorem ec70422_1120_1_468 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1120_1_337 n) ec70422_1120_1_332 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1120_1_337 n) (Nat.add ec70422_1120_1_329 ec70422_1120_1_332) (Bool.or Bool.false Bool.true) :=
  fun (n : Real) ↦ ec70422_1120_1_346 n ec70422_1120_1_329 ec70422_1120_1_332 Bool.false Bool.true (ec70422_1120_1_467 n)

omit [Fintype I] in
theorem ec70422_1120_1_473 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1120_1_337 n) ec70422_1120_1_351 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1120_1_337 n) (Nat.add ec70422_1120_1_348 ec70422_1120_1_351) (Bool.or Bool.true Bool.true) :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ ec70422_1120_1_346 n ec70422_1120_1_348 ec70422_1120_1_351 Bool.true Bool.true (ec70422_1120_1_472 n hn)

omit [Fintype I] in
theorem ec70422_1120_1_475 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → Not (@LE.le.{0} Real Real.instLE (ec70422_1120_1_218 n) (ec70422_1120_1_118 n)) → False :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) (h : Not (@LE.le.{0} Real Real.instLE (ec70422_1120_1_218 n) (ec70422_1120_1_118 n))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 70864) ec70422_1120_1_153 (ec70422_1120_1_333 n) (Nat.add ec70422_1120_1_348 ec70422_1120_1_351) (ec70422_1120_1_473 n hn (ec70422_1120_1_468 n (ec70422_1120_1_465 n hn (ec70422_1120_1_346 n ec70422_1120_1_299 ec70422_1120_1_314 Bool.false Bool.true (ec70422_1120_1_340 n ec70422_1120_1_298 Bool.false (nat_lit 255) (ec70422_1120_1_437 n ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.true (ec70422_1120_1_223 n) (ec70422_1120_1_182 n) Bool.false (nat_lit 4) (nat_lit 1) (ec70422_1120_1_228 n) (@Eq.refl.{1} Bool Bool.true)).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 20) ec70422_1120_1_18 (ec70422_1120_1_277 n) (Nat.add ec70422_1120_1_66 ec70422_1120_1_121) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec70422_1120_1_182 n) (nat_lit 0) (ec70422_1120_1_33 ec70422_1120_1_8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec70422_1120_1_282 n)) (ec70422_1120_1_284 n ec70422_1120_1_8 (ec70422_1120_1_182 n) (ec70422_1120_1_231 n) (ec70422_1120_1_283 n)) (nat_lit 3) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec70422_1120_1_282 n) ec70422_1120_1_66 ec70422_1120_1_121 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec70422_1120_1_282 n) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec70422_1120_1_223 n) (nat_lit 0) ec70422_1120_1_48 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec70422_1120_1_282 n)) (ec70422_1120_1_285 n (nat_lit 1) (ec70422_1120_1_223 n) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) (ec70422_1120_1_320 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec70422_1120_1_218 n) (ec70422_1120_1_223 n) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec70422_1120_1_118 n) (ec70422_1120_1_218 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules n ec70422_1120_1_26 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 4))).1 (ec70422_1120_1_474 n h)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe (ec70422_1120_1_218 n) (ec70422_1120_1_223 n) (ec70422_1120_1_195 n)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec70422_1120_1_282 n) (ec70422_1120_1_223 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec70422_1120_1_182 n)) ec70422_1120_1_46 ec70422_1120_1_88 (ec70422_1120_1_284 n (nat_lit 1) (ec70422_1120_1_223 n) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) (ec70422_1120_1_320 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec70422_1120_1_282 n) (ec70422_1120_1_182 n) ec70422_1120_1_75 (nat_lit 4) (ec70422_1120_1_285 n ec70422_1120_1_8 (ec70422_1120_1_182 n) (ec70422_1120_1_231 n) (ec70422_1120_1_283 n))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec70422_1120_1_223 n) (ec70422_1120_1_182 n) Bool.false (nat_lit 4) (nat_lit 0) (ec70422_1120_1_228 n)))))))) (ec70422_1120_1_346 n ec70422_1120_1_263 ec70422_1120_1_295 Bool.true Bool.false (ec70422_1120_1_340 n ec70422_1120_1_259 Bool.true (nat_lit 255) (ec70422_1120_1_439 n (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.true (ec70422_1120_1_118 n) (ec70422_1120_1_218 n) (ec70422_1120_1_474 n h) ((ec70422_1120_1_93 n).1 (ec70422_1120_1_350 n hn))))) (ec70422_1120_1_464 n hn)))))) (@Eq.refl.{1} Bool Bool.true)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma L_le (hn : 10 ≤ n) : generatorBound ⌊n⌋₊ ≤ n ^ 8 := by
  exact (@Classical.byContradiction (@LE.le Real Real.instLE (ec70422_1120_1_218 n) (ec70422_1120_1_118 n)) (ec70422_1120_1_475 n hn))

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_38 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2644) ec70422_1298_1_18

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_42 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) ec70422_1298_1_3

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_49 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 164) ec70422_1298_1_11

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_55 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec70422_1298_1_30

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_56 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40) ec70422_1298_1_17

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_58 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15360) ec70422_1298_1_8

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_92 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec70422_1298_1_61

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_98 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 152) ec70422_1298_1_54

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_102 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec70422_1298_1_44

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_103 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec70422_1298_1_47

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_109 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48) ec70422_1298_1_67

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_113 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 164) ec70422_1298_1_49

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_115 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 118600) ec70422_1298_1_39

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_116 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55968) ec70422_1298_1_45

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_118 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 37848) ec70422_1298_1_59

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_194 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1759159314023200) ec70422_1298_1_107

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_197 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 118600) ec70422_1298_1_115

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_207 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 27090000) ec70422_1298_1_105

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_231 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1759159314023200) ec70422_1298_1_194

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_336 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1759159314023200) ec70422_1298_1_231

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_361 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1759159314023200) ec70422_1298_1_336

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_384 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1759159314023200) ec70422_1298_1_361

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_394 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1759159314023200) ec70422_1298_1_384

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_409 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1759159314023200) ec70422_1298_1_394

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_412 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1917644) ec70422_1298_1_398

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_419 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1759159314023200) ec70422_1298_1_409

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_433 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1917644) ec70422_1298_1_412

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_446 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1759159314023200) ec70422_1298_1_419

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_447 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1917644) ec70422_1298_1_433

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_459 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 15360) ec70422_1298_1_58 ec70422_1298_1_403

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_460 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1917644) ec70422_1298_1_447

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_461 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1759159314023200) ec70422_1298_1_446

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_479 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1917644) ec70422_1298_1_460

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_484 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1759159314023200) ec70422_1298_1_461

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_493 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1917644) ec70422_1298_1_479

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_497 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1759159314023200) ec70422_1298_1_484

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_502 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1759159314023200) ec70422_1298_1_497

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_505 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1917644) ec70422_1298_1_493

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_516 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1759159314023200) ec70422_1298_1_502

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_525 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40) ec70422_1298_1_56 (ec70422_1298_1_486 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_538 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1759159314023200) ec70422_1298_1_516

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_550 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1759159314023200) ec70422_1298_1_538

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_556 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1759159314023200) ec70422_1298_1_550

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_561 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2644) ec70422_1298_1_38 ec70422_1298_1_521

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_570 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec70422_1298_1_61 ec70422_1298_1_517

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_572 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1759159314023200) ec70422_1298_1_556

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_579 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676) ec70422_1298_1_42 ec70422_1298_1_530

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_581 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec70422_1298_1_55 ec70422_1298_1_537

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_605 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48) ec70422_1298_1_109 (ec70422_1298_1_542 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_652 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec70422_1298_1_92 (ec70422_1298_1_584 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_669 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 27090000) ec70422_1298_1_207 ec70422_1298_1_576

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_671 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55968) ec70422_1298_1_116 (ec70422_1298_1_602 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_691 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 152) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 152) ec70422_1298_1_54) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 152) ec70422_1298_1_54 ec70422_1298_1_152 (ec70422_1298_1_554 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_693 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (n : Real) ↦ ec70422_1298_1_164 (ec70422_1298_1_616 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_694 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec70422_1298_1_102 ec70422_1298_1_622

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_700 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec70422_1298_1_103 ec70422_1298_1_617

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_705 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 37848) ec70422_1298_1_118 ec70422_1298_1_620

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_707 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec70422_1298_1_164 ec70422_1298_1_619

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_748 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec70422_1298_1_41) :=
  fun (n : Real) ↦ ec70422_1298_1_371 (ec70422_1298_1_618 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_754 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec70422_1298_1_43) :=
  fun (n : Real) ↦ ec70422_1298_1_363 (ec70422_1298_1_623 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_755 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 164) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 164) ec70422_1298_1_49) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 164) ec70422_1298_1_49 (ec70422_1298_1_477 n) (ec70422_1298_1_480 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_761 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 152) ec70422_1298_1_98 (ec70422_1298_1_691 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_781 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec70422_1298_1_7) :=
  fun (n : Real) ↦ ec70422_1298_1_62 (ec70422_1298_1_450 n) (ec70422_1298_1_558 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_782 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec70422_1298_1_26) :=
  fun (n : Real) ↦ ec70422_1298_1_60 (ec70422_1298_1_450 n) (ec70422_1298_1_559 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_783 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (n : Real) ↦ ec70422_1298_1_183 (ec70422_1298_1_748 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_792 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (n : Real) ↦ ec70422_1298_1_195 (ec70422_1298_1_754 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_800 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 164) ec70422_1298_1_113 (ec70422_1298_1_755 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_813 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 118600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 118600) ec70422_1298_1_115) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 118600) ec70422_1298_1_115 (ec70422_1298_1_402 n) ec70422_1298_1_640

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_823 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1759159314023200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1759159314023200) ec70422_1298_1_194) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1759159314023200) ec70422_1298_1_194 ec70422_1298_1_408 (ec70422_1298_1_664 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_824 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec70422_1298_1_41) :=
  fun (n : Real) ↦ ec70422_1298_1_371 (ec70422_1298_1_782 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_827 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec70422_1298_1_43) :=
  fun (n : Real) ↦ ec70422_1298_1_363 (ec70422_1298_1_781 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_834 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 118600) ec70422_1298_1_197 (ec70422_1298_1_813 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_847 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (n : Real) ↦ ec70422_1298_1_183 (ec70422_1298_1_824 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_850 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (n : Real) ↦ ec70422_1298_1_195 (ec70422_1298_1_827 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_888 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1917644) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1917644) ec70422_1298_1_99) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1917644) ec70422_1298_1_99 (ec70422_1298_1_745 n) (ec70422_1298_1_606 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_925 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1917644) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1917644) ec70422_1298_1_190) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1917644) ec70422_1298_1_190 ec70422_1298_1_408 (ec70422_1298_1_888 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_939 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1917644) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1917644) ec70422_1298_1_242) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1917644) ec70422_1298_1_242 ec70422_1298_1_37 (ec70422_1298_1_925 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_958 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1917644) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1917644) ec70422_1298_1_320) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1917644) ec70422_1298_1_320 ec70422_1298_1_411 (ec70422_1298_1_939 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_965 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1759159314023200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1759159314023200) ec70422_1298_1_231) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1759159314023200) ec70422_1298_1_231 (ec70422_1298_1_895 n) (ec70422_1298_1_823 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_971 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1917644) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1917644) ec70422_1298_1_365) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1917644) ec70422_1298_1_365 (ec70422_1298_1_302 n) (ec70422_1298_1_958 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_978 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1759159314023200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1759159314023200) ec70422_1298_1_336) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1759159314023200) ec70422_1298_1_336 (ec70422_1298_1_347 n) (ec70422_1298_1_965 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_989 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1759159314023200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1759159314023200) ec70422_1298_1_361) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1759159314023200) ec70422_1298_1_361 (ec70422_1298_1_302 n) (ec70422_1298_1_978 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_995 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1917644) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1917644) ec70422_1298_1_381) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1917644) ec70422_1298_1_381 (ec70422_1298_1_586 n) (ec70422_1298_1_971 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_998 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1759159314023200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1759159314023200) ec70422_1298_1_384) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1759159314023200) ec70422_1298_1_384 (ec70422_1298_1_388 n) (ec70422_1298_1_989 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_1003 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1917644) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1917644) ec70422_1298_1_398) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1917644) ec70422_1298_1_398 (ec70422_1298_1_463 n) (ec70422_1298_1_995 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_1004 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1759159314023200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1759159314023200) ec70422_1298_1_394) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1759159314023200) ec70422_1298_1_394 (ec70422_1298_1_402 n) (ec70422_1298_1_998 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_1009 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1759159314023200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1759159314023200) ec70422_1298_1_409) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1759159314023200) ec70422_1298_1_409 (ec70422_1298_1_4 n) (ec70422_1298_1_1004 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_1010 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1917644) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1917644) ec70422_1298_1_412) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1917644) ec70422_1298_1_412 (ec70422_1298_1_402 n) (ec70422_1298_1_1003 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_1013 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1917644) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1917644) ec70422_1298_1_433) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1917644) ec70422_1298_1_433 (ec70422_1298_1_4 n) (ec70422_1298_1_1010 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_1014 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1759159314023200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1759159314023200) ec70422_1298_1_419) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1759159314023200) ec70422_1298_1_419 (ec70422_1298_1_404 n) (ec70422_1298_1_1009 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_1020 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1917644) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1917644) ec70422_1298_1_447) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1917644) ec70422_1298_1_447 ec70422_1298_1_34 (ec70422_1298_1_1013 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_1022 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1917644) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1917644) ec70422_1298_1_460) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1917644) ec70422_1298_1_460 ec70422_1298_1_36 (ec70422_1298_1_1020 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_1029 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1917644) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1917644) ec70422_1298_1_479) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1917644) ec70422_1298_1_479 (ec70422_1298_1_674 n) (ec70422_1298_1_1022 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_1031 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1759159314023200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1759159314023200) ec70422_1298_1_446) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1759159314023200) ec70422_1298_1_446 (ec70422_1298_1_902 n) (ec70422_1298_1_1014 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_1032 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1917644) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1917644) ec70422_1298_1_493) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1917644) ec70422_1298_1_493 ec70422_1298_1_80 (ec70422_1298_1_1029 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_1034 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1759159314023200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1759159314023200) ec70422_1298_1_461) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1759159314023200) ec70422_1298_1_461 (ec70422_1298_1_375 n) (ec70422_1298_1_1031 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_1039 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1917644) ec70422_1298_1_505 (ec70422_1298_1_1032 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_1049 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1759159314023200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1759159314023200) ec70422_1298_1_484) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1759159314023200) ec70422_1298_1_484 (ec70422_1298_1_546 n) (ec70422_1298_1_1034 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_1056 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1759159314023200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1759159314023200) ec70422_1298_1_497) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1759159314023200) ec70422_1298_1_497 (ec70422_1298_1_908 n) (ec70422_1298_1_1049 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_1057 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1759159314023200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1759159314023200) ec70422_1298_1_502) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1759159314023200) ec70422_1298_1_502 (ec70422_1298_1_740 n) (ec70422_1298_1_1056 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_1058 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1759159314023200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1759159314023200) ec70422_1298_1_516) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1759159314023200) ec70422_1298_1_516 (ec70422_1298_1_462 n) (ec70422_1298_1_1057 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_1061 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1759159314023200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1759159314023200) ec70422_1298_1_538) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1759159314023200) ec70422_1298_1_538 (ec70422_1298_1_742 n) (ec70422_1298_1_1058 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_1067 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1759159314023200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1759159314023200) ec70422_1298_1_550) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1759159314023200) ec70422_1298_1_550 (ec70422_1298_1_736 n) (ec70422_1298_1_1061 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_1069 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1759159314023200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1759159314023200) ec70422_1298_1_556) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1759159314023200) ec70422_1298_1_556 (ec70422_1298_1_489 n) (ec70422_1298_1_1067 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_1071 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1759159314023200) ec70422_1298_1_572 (ec70422_1298_1_1069 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_1 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_2 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3689348814741910328400) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_5 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45642365268) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_8 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3400) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_14 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3862684) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_18 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_19 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 77371031094407382818357248) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_20 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_22 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8788) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_24 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516700921888) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_27 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 433408) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_28 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_30 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 27090000) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_32 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_33 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 68040) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_34 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7737123400859219351784652800) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_35 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_36 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_37 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_50 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45642365268) ec70422_1646_1_5

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_51 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 433408) ec70422_1646_1_27

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_53 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 27090000) ec70422_1646_1_30

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_54 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec70422_1646_1_18

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_57 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3689348814741910328400) ec70422_1646_1_2

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_59 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec70422_1646_1_20

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_62 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7737123400859219351784652800) ec70422_1646_1_34

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_64 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8788) ec70422_1646_1_22 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8788) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8788) ec70422_1646_1_22) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8788) ec70422_1646_1_22

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_70 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec70422_1646_1_28

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_71 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec70422_1646_1_20 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec70422_1646_1_20) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec70422_1646_1_20

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_77 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8788) ec70422_1646_1_22

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_78 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516700921888) ec70422_1646_1_24

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_88 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) :=
  fun (K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4) (nat_lit 1) K (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4))

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_102 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec70422_1646_1_59 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec70422_1646_1_59) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec70422_1646_1_59

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_114 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec70422_1646_1_59

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_116 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8788) ec70422_1646_1_77

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_121 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 27090000) ec70422_1646_1_53

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_124 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8788) ec70422_1646_1_77 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8788) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8788) ec70422_1646_1_77) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8788) ec70422_1646_1_77

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_153 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  ec70422_1646_1_36 ec70422_1646_1_43 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_157 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec70422_1646_1_114 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec70422_1646_1_114

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_173 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8788) ec70422_1646_1_116 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8788) ec70422_1646_1_116

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_205 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676) (nat_lit 1) ec70422_1646_1_89 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 676))

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_206 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7737123400859219351784652800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7737123400859219351784652800) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7737123400859219351784652800) (nat_lit 1) ec70422_1646_1_89 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7737123400859219351784652800))

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_208 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) (nat_lit 1) ec70422_1646_1_89 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944))

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_209 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 77371031094407382818357248) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 77371031094407382818357248) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 77371031094407382818357248) (nat_lit 1) ec70422_1646_1_89 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 77371031094407382818357248))

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_211 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 45642365268) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45642365268) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 45642365268) (nat_lit 1) ec70422_1646_1_89 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 45642365268))

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_223 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3862684) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3862684) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3862684) (nat_lit 1) ec70422_1646_1_89 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3862684))

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_225 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) (nat_lit 1) ec70422_1646_1_89 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076))

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_234 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 27090000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 27090000) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 27090000) (nat_lit 1) ec70422_1646_1_89 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 27090000))

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_235 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8788) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8788) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8788) (nat_lit 1) ec70422_1646_1_89 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8788))

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_239 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 433408) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 433408) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 433408) (nat_lit 1) ec70422_1646_1_89 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 433408))

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_242 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 68040) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 68040) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 68040) (nat_lit 1) ec70422_1646_1_89 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 68040))

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_246 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3689348814741910328400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3689348814741910328400) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3689348814741910328400) (nat_lit 1) ec70422_1646_1_89 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3689348814741910328400))

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_253 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) (nat_lit 1) ec70422_1646_1_89 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680))

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_254 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) (nat_lit 1) ec70422_1646_1_89 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44))

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_255 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516700921888) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516700921888) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516700921888) (nat_lit 1) ec70422_1646_1_89 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4835703278458516700921888))

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_343 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec70422_1646_1_20) :=
  ec70422_1646_1_71 ec70422_1646_1_46 ec70422_1646_1_153

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_358 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7737123400859219351784652800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7737123400859219351784652800) ec70422_1646_1_34) :=
  fun (K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7737123400859219351784652800) ec70422_1646_1_34 (ec70422_1646_1_23 K) ec70422_1646_1_206

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_360 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3689348814741910328400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3689348814741910328400) ec70422_1646_1_2) :=
  fun (K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3689348814741910328400) ec70422_1646_1_2 (ec70422_1646_1_23 K) ec70422_1646_1_246

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_361 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8788) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8788) ec70422_1646_1_22) :=
  fun (n : Real) ↦ ec70422_1646_1_64 (ec70422_1646_1_12 n) ec70422_1646_1_235

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_362 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 45642365268) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45642365268) ec70422_1646_1_5) :=
  fun (K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 45642365268) ec70422_1646_1_5 (ec70422_1646_1_23 K) ec70422_1646_1_211

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_364 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516700921888) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516700921888) ec70422_1646_1_24) :=
  fun (K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516700921888) ec70422_1646_1_24 (ec70422_1646_1_23 K) ec70422_1646_1_255

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_374 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 27090000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 27090000) ec70422_1646_1_30) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 27090000) ec70422_1646_1_30 ec70422_1646_1_43 ec70422_1646_1_234

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_414 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 68040) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 68040) ec70422_1646_1_33) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 68040) ec70422_1646_1_33 ec70422_1646_1_133 ec70422_1646_1_242

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_434 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3400) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3400) (nat_lit 1) ec70422_1646_1_388 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3400))

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_466 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec70422_1646_1_59) :=
  ec70422_1646_1_102 ec70422_1646_1_44 ec70422_1646_1_343

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_476 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 27090000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 27090000) ec70422_1646_1_53) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 27090000) ec70422_1646_1_53 ec70422_1646_1_46 ec70422_1646_1_374

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_522 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3689348814741910328400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3689348814741910328400) ec70422_1646_1_57) :=
  fun (K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3689348814741910328400) ec70422_1646_1_57 ec70422_1646_1_133 (ec70422_1646_1_360 K)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_529 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7737123400859219351784652800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7737123400859219351784652800) ec70422_1646_1_62) :=
  fun (K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7737123400859219351784652800) ec70422_1646_1_62 ec70422_1646_1_133 (ec70422_1646_1_358 K)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_530 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516700921888) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516700921888) ec70422_1646_1_78) :=
  fun (K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516700921888) ec70422_1646_1_78 ec70422_1646_1_133 (ec70422_1646_1_364 K)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_535 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec70422_1646_1_32) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) ec70422_1646_1_32 ec70422_1646_1_346 ec70422_1646_1_254

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_543 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3400) ec70422_1646_1_8) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3400) ec70422_1646_1_8 ec70422_1646_1_44 ec70422_1646_1_434

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_555 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 433408) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 433408) ec70422_1646_1_27) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 433408) ec70422_1646_1_27 (ec70422_1646_1_375 n) ec70422_1646_1_239

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_557 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 77371031094407382818357248) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 77371031094407382818357248) ec70422_1646_1_19) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 77371031094407382818357248) ec70422_1646_1_19 (ec70422_1646_1_370 n) ec70422_1646_1_209

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_563 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8788) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8788) ec70422_1646_1_22) :=
  ec70422_1646_1_64 ec70422_1646_1_390 ec70422_1646_1_235

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_566 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec70422_1646_1_28) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) ec70422_1646_1_28 ec70422_1646_1_388 ec70422_1646_1_225

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_567 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3862684) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3862684) ec70422_1646_1_14) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3862684) ec70422_1646_1_14 ec70422_1646_1_388 ec70422_1646_1_223

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_569 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec70422_1646_1_18) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) ec70422_1646_1_18 ec70422_1646_1_388 ec70422_1646_1_208

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_577 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec70422_1646_1_37) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) ec70422_1646_1_37 ec70422_1646_1_388 ec70422_1646_1_253

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_579 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) ec70422_1646_1_1) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676) ec70422_1646_1_1 ec70422_1646_1_388 ec70422_1646_1_205

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_652 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 27090000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 27090000) ec70422_1646_1_121) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 27090000) ec70422_1646_1_121 ec70422_1646_1_44 ec70422_1646_1_476

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_675 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 433408) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 433408) ec70422_1646_1_51) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 433408) ec70422_1646_1_51 (ec70422_1646_1_12 n) (ec70422_1646_1_555 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_680 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 45642365268) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45642365268) ec70422_1646_1_50) :=
  fun (K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 45642365268) ec70422_1646_1_50 ec70422_1646_1_390 (ec70422_1646_1_362 K)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_689 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8788) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8788) ec70422_1646_1_77) :=
  fun (n : Real) ↦ ec70422_1646_1_124 ec70422_1646_1_390 (ec70422_1646_1_361 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_693 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec70422_1646_1_54) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) ec70422_1646_1_54 ec70422_1646_1_44 ec70422_1646_1_569

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_LabelLifts
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Small lifts of labels

Given a valid point u and a prime ℓ not dividing Z(x), reduce the x
(and the t) entries mod ℓ^(m+1) and lift to representatives of small
size. At this new x', the values N(x')/Z(x') needn't be integers.
This is the reason for the homogenizing entry w: we can lift it to a
multiple of Z(x'), so that w'·N(x')/Z(x') is integral.
-/

namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame

open MvPolynomial
open Real (exp log)

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] {C : Frame I A}

section
variable {R : Type} [CommRing R]

-- On valid points with Z-unit, the residues of x, w and t determine
-- all the residues.
lemma lab_congr {u v : LabelData I A} (hu : C.Valid u) (hv : C.Valid v)
    (unit : IsUnit (C.z u.x : R))
    (hx : ∀ i, (u.x i : R) = ↑(v.x i)) (hw : (u.w : R) = ↑v.w)
    (ht : ∀ a, (u.t a : R) = ↑(v.t a)) (i : Index I A) :
    (C.label u i : R) = ↑(C.label v i) := by
  cases i with
  | y a i =>
      rw [label, label]
      apply unit.mul_left_cancel
      have hz : (C.z u.x : R) = ↑(C.z v.x) := eval_congr hx _
      rw [← Int.cast_mul, ← hu.2, hz, ← Int.cast_mul, ← hv.2,
        Int.cast_mul, Int.cast_mul, hw, eval_congr hx]
  | _ =>
      simp only [label, twist, retractionFactor, linear, z, clearingFactor, j, jac,
        Int.cast_mul, Int.cast_pow, Int.cast_sum, eval_congr hx, hx, hw, ht]
end

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame
end


