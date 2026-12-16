-- Prove2me | Definitions.hex_3f.hex_a1.Def_OAIQ844VE222
-- name    : OAIQ844VE222
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T18:46:28.44048+00:00
-- url     : https://prove2.me/theorems/3fa1dea1-fa76-5a4f-9871-a780cc59a021
-- title:
--   Definitions bundle OAIQ844VE222 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 688 declarations of OpenAI's Lean: 489 definitions and 199 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_1080`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_1111`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_1162`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_1163`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_1165`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_1166`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_1167`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_1171`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_1174`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_1176`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_1177`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_1178`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_1181`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_1190`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_1192`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_1203`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_1204`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_1208`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_1210`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_1212`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_1214`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_1216`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_1233`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_1243`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_1244`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_1245`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_1250`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_1261`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_1781`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_1782`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_1786`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_1800`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_1804`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_1810`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_351`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_356`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_359`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_379`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_386`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_389` and 449 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_ChartCertificate`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ChartCertificate.lean), [`EffectiveVojta_Jacobian_WittLengthThreshold`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/WittLengthThreshold.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE207` and `OAIQ844VE208` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE231`, `OAIQ844VE232`, `OAIQ844VE234` and `OAIQ844VE235`.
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
import Definitions.hex_42.hex_43.Def_OAIQ844VE207
import Definitions.hex_43.hex_22.Def_OAIQ844VE208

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
theorem ec76064_4235_1_655 :
    ∀ (B K : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) B → @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) B (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))) K → @LE.le.{0} Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec76064_4235_1_141 K) :=
  fun (B K : Real) (hB : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) B) (hBK : @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) B (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))) K) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec76064_4235_1_141 K) (ec76064_4235_1_654 B K hB hBK)

omit [Fintype I] in
theorem ec76064_4235_1_656 :
    ∀ (L : Nat) (B K : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) B → @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) B (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))) K → @LT.lt.{0} Real Real.instLT (ec76064_4235_1_141 K) (ec76064_4235_1_308 L K) → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec76064_4235_1_308 L K) :=
  fun (L : Nat) (B K : Real) (hB : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) B) (hBK : @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) B (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))) K) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec76064_4235_1_141 K) (ec76064_4235_1_308 L K) (ec76064_4235_1_655 B K hB hBK)

omit [Fintype I] in
theorem ec76064_4235_1_709 :
    ∀ (L : Nat) (B K : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) B → @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) B (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))) K → Not (ec76064_4235_1_25 (ec76064_4235_1_308 L K) (ec76064_4235_1_137 K)) → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec76064_4235_1_308 L K) :=
  fun (L : Nat) (B K : Real) (hB : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) B) (hBK : @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) B (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))) K) (h : Not (ec76064_4235_1_25 (ec76064_4235_1_308 L K) (ec76064_4235_1_137 K))) ↦ ec76064_4235_1_656 L B K hB hBK (ec76064_4235_1_708 L K h)

omit [Fintype I] in
theorem ec76064_4235_1_710 :
    ∀ (L : Nat) (B K : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) B → @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) B (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))) K → Not (ec76064_4235_1_25 (ec76064_4235_1_308 L K) (ec76064_4235_1_137 K)) → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec76064_4235_1_34 L) :=
  fun (L : Nat) (B K : Real) (hB : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) B) (hBK : @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) B (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))) K) (h : Not (ec76064_4235_1_25 (ec76064_4235_1_308 L K) (ec76064_4235_1_137 K))) ↦ ec76064_4235_1_64 L (ec76064_4235_1_82 L (ec76064_4235_1_693 L K) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec76064_4235_1_78 L (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec76064_4235_1_252 K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec76064_4235_1_693 L K) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec76064_4235_1_694 L K).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec76064_4235_1_179 K) (ec76064_4235_1_252 K) ((ec76064_4235_1_164 K).2.2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules K ec76064_4235_1_44 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 1))).1) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec76064_4235_1_252 K) (ec76064_4235_1_179 K) (ec76064_4235_1_400 K)))) (ec76064_4235_1_709 L B K hB hBK h))

omit [Fintype I] in
theorem ec76064_4235_1_711 :
    ∀ (L : Nat) (B K : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) B → @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast L) B → @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) B (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))) K → Not (ec76064_4235_1_25 (ec76064_4235_1_308 L K) (ec76064_4235_1_137 K)) → False :=
  fun (L : Nat) (B K : Real) (hB : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) B) (hL : @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast L) B) (hBK : @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) B (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))) K) (h : Not (ec76064_4235_1_25 (ec76064_4235_1_308 L K) (ec76064_4235_1_137 K))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 40) ec76064_4235_1_155 (ec76064_4235_1_466 L B K) (Nat.add ec76064_4235_1_458 ec76064_4235_1_494) (ec76064_4235_1_704 L B K ec76064_4235_1_458 ec76064_4235_1_494 Bool.false Bool.true (ec76064_4235_1_704 L B K ec76064_4235_1_422 ec76064_4235_1_424 Bool.false Bool.false (ec76064_4235_1_704 L B K ec76064_4235_1_325 ec76064_4235_1_354 Bool.false Bool.false (ec76064_4235_1_707 L B K (ec76064_4235_1_3 B) (ec76064_4235_1_11 K) ec76064_4235_1_213 ec76064_4235_1_184 (ec76064_4235_1_699 L B K ec76064_4235_1_84 (ec76064_4235_1_3 B) (ec76064_4235_1_347 K) (ec76064_4235_1_706 L B K)) (ec76064_4235_1_557 L B K) (ec76064_4235_1_632 B K hB hBK (ec76064_4235_1_83 L B (ec76064_4235_1_710 L B K hB hBK h) hL))) (ec76064_4235_1_477 L B K (ec76064_4235_1_74 K) (ec76064_4235_1_150 K) ec76064_4235_1_268 ec76064_4235_1_221 (ec76064_4235_1_699 L B K ec76064_4235_1_142 (ec76064_4235_1_74 K) (ec76064_4235_1_459 L B K) (ec76064_4235_1_475 L B K)) (ec76064_4235_1_703 L B K ec76064_4235_1_102 (ec76064_4235_1_150 K) (ec76064_4235_1_695 B K) (ec76064_4235_1_698 L B K)) (ec76064_4235_1_349 K))) (ec76064_4235_1_589 L B K)) (ec76064_4235_1_609 L B K (ec76064_4235_1_704 L B K ec76064_4235_1_340 ec76064_4235_1_435 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec76064_4235_1_702 L B K) (ec76064_4235_1_150 K) (ec76064_4235_1_697 L K) ec76064_4235_1_224 ec76064_4235_1_232 (ec76064_4235_1_699 L B K ec76064_4235_1_102 (ec76064_4235_1_150 K) (ec76064_4235_1_695 B K) (ec76064_4235_1_698 L B K)) (ec76064_4235_1_703 L B K ec76064_4235_1_112 (ec76064_4235_1_697 L K) (ec76064_4235_1_696 B K) (ec76064_4235_1_705 L B K)) (ec76064_4235_1_153 K (ec76064_4235_1_693 L K) (ec76064_4235_1_708 L K h) (ec76064_4235_1_654 B K hB hBK))) (ec76064_4235_1_704 L B K ec76064_4235_1_414 ec76064_4235_1_343 Bool.false Bool.false (ec76064_4235_1_478 L B K (ec76064_4235_1_697 L K) (ec76064_4235_1_75 L (ec76064_4235_1_265 K)) ec76064_4235_1_233 ec76064_4235_1_358 (ec76064_4235_1_699 L B K ec76064_4235_1_112 (ec76064_4235_1_697 L K) (ec76064_4235_1_696 B K) (ec76064_4235_1_705 L B K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec76064_4235_1_702 L B K) (ec76064_4235_1_69 L) (ec76064_4235_1_265 K) ec76064_4235_1_248 ec76064_4235_1_262 (ec76064_4235_1_703 L B K ec76064_4235_1_124 (ec76064_4235_1_69 L) (ec76064_4235_1_700 L B K) (ec76064_4235_1_701 L B K)) (ec76064_4235_1_703 L B K ec76064_4235_1_135 (ec76064_4235_1_265 K) (ec76064_4235_1_447 L B K) (ec76064_4235_1_526 L B K))) ((ec76064_4235_1_694 L K).2.2.2.2.1 (ec76064_4235_1_709 L B K hB hBK h))) (ec76064_4235_1_707 L B K (ec76064_4235_1_69 L) (ec76064_4235_1_3 B) ec76064_4235_1_245 ec76064_4235_1_209 (ec76064_4235_1_699 L B K ec76064_4235_1_124 (ec76064_4235_1_69 L) (ec76064_4235_1_700 L B K) (ec76064_4235_1_701 L B K)) (ec76064_4235_1_703 L B K ec76064_4235_1_84 (ec76064_4235_1_3 B) (ec76064_4235_1_347 K) (ec76064_4235_1_706 L B K)) (ec76064_4235_1_91 L B hL (ec76064_4235_1_710 L B K hB hBK h))))))) (@Eq.refl.{1} Bool Bool.true)

omit [Fintype I] in
theorem ec76064_4235_1_712 :
    ∀ (L : Nat) (B K : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) B → @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast L) B → @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) B (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))) K → ec76064_4235_1_25 (ec76064_4235_1_308 L K) (ec76064_4235_1_137 K) :=
  fun (L : Nat) (B K : Real) (hB : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) B) (hL : @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast L) B) (hBK : @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) B (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))) K) ↦ @Classical.byContradiction (ec76064_4235_1_25 (ec76064_4235_1_308 L K) (ec76064_4235_1_137 K)) (ec76064_4235_1_711 L B K hB hL hBK)

omit [Fintype I] in
theorem ec76064_4235_1_716 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (m p L : Nat) (B H K : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) B → @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast L) B → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) H → @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) B (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))) K → @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 20) (instOfNatNat (nat_lit 20))))) (@Nat.cast.{0} Real Real.instNatCast m) → @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) p → @Eq.{1} Real (ec76064_4235_1_332 L H K) (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@Nat.cast.{0} Real Real.instNatCast L) H) (ec76064_4235_1_246 K)) → @OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.Concentrated I ec_h0 m p (ec76064_4235_1_311 m p) (ec76064_4235_1_332 L H K) (ec76064_4235_1_249 K) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@Nat.cast.{0} Real Real.instNatCast (OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.reserve L)) (Real.exp (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_4235_1_332 L H K) (ec76064_4235_1_249 K)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (@Nat.cast.{0} Real Real.instNatCast (OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.reserve L)) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))) → @OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.AtScale' I ec_h0 m p (ec76064_4235_1_311 m p) L H (ec76064_4235_1_137 K) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (m p L : Nat) (B H K : Real) (hB : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) B) (hL : @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast L) B) (hh : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) H) (hBK : @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) B (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))) K) (hm : @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 20) (instOfNatNat (nat_lit 20))))) (@Nat.cast.{0} Real Real.instNatCast m)) (hp : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) p) ↦ ec76064_4235_1_692 I ec_h0 m p L B H K hB hh hBK hm hp (ec76064_4235_1_712 L B K hB hL hBK)

omit [Fintype I] in
theorem ec76064_4235_1_717 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (m p L : Nat) (B H K : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) B → @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast L) B → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) H → @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) B (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))) K → @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 20) (instOfNatNat (nat_lit 20))))) (@Nat.cast.{0} Real Real.instNatCast m) → @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) p → @OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.Concentrated I ec_h0 m p (ec76064_4235_1_311 m p) (ec76064_4235_1_332 L H K) (ec76064_4235_1_249 K) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@Nat.cast.{0} Real Real.instNatCast (OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.reserve L)) (Real.exp (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_4235_1_332 L H K) (ec76064_4235_1_249 K)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (@Nat.cast.{0} Real Real.instNatCast (OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.reserve L)) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))) → @OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.AtScale' I ec_h0 m p (ec76064_4235_1_311 m p) L H (ec76064_4235_1_137 K) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (m p L : Nat) (B H K : Real) (hB : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) B) (hL : @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast L) B) (hh : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) H) (hBK : @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) B (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))) K) (hm : @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 20) (instOfNatNat (nat_lit 20))))) (@Nat.cast.{0} Real Real.instNatCast m)) (hp : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) p) ↦ ec76064_4235_1_716 I ec_h0 m p L B H K hB hL hh hBK hm hp (@rfl.{1} Real (ec76064_4235_1_332 L H K))

omit [Fintype I] in
theorem ec76064_4235_1_718 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (m p L : Nat) (B H K : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) B → @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast (@Fintype.card.{0} I ec_h0)) B → @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast L) B → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) H → @LE.le.{0} Real Real.instLE H B → @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) B (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))) K → @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 20) (instOfNatNat (nat_lit 20))))) (@Nat.cast.{0} Real Real.instNatCast m) → @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) p → @OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.AtScale' I ec_h0 m p (ec76064_4235_1_311 m p) L H (ec76064_4235_1_137 K) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (m p L : Nat) (B H K : Real) (hB : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) B) (hi : @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast (@Fintype.card.{0} I ec_h0)) B) (hL : @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast L) B) (hh : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) H) (hH : @LE.le.{0} Real Real.instLE H B) (hBK : @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) B (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))) K) (hm : @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 20) (instOfNatNat (nat_lit 20))))) (@Nat.cast.{0} Real Real.instNatCast m)) (hp : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) p) ↦ ec76064_4235_1_717 I ec_h0 m p L B H K hB hL hh hBK hm hp (ec76064_4235_1_715 I ec_h0 m p L B H K hB hi hL hh hH hBK hm hp)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
/-- The positive-slot statement with an explicit threshold. -/
theorem atScale_explicit (hB : 10 ≤ B)
    (hi : Fintype.card I ≤ B) (hL : L ≤ B) (hh : 0 ≤ H) (hH : H ≤ B)
    (hBK : exp (B ^ 8) ≤ K)
    (hm : exp (K ^ 20) ≤ m) (hp : 0 < p) :
    AtScale I m p ((m : ℝ) ^ 3 * (p : ℝ) ^ m) L H (1 / K) := by
  exact (by rename_i ec_h0; exact (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.weaken I ec_h0 m p L H (ec76064_4235_1_311 m p) (ec76064_4235_1_137 K) (ec76064_4235_1_718 I ec_h0 m p L B H K hB hi hL hh hH hBK hm hp)))

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_ChartCertificate
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instAddCommGroup _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instIsOrderedAddMonoid _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderZ _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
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
@[reducible] noncomputable def ec70422_1646_1_351 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3689348814741910328400) ec70422_1646_1_330

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_356 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3862684) ec70422_1646_1_332

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_359 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516700921888) ec70422_1646_1_326

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_379 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 77371031094407382818357248) ec70422_1646_1_345

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_386 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516700921888) ec70422_1646_1_359

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_389 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7737123400859219351784652800) ec70422_1646_1_352

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_392 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3689348814741910328400) ec70422_1646_1_351

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_405 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3689348814741910328400) ec70422_1646_1_392

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_406 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 77371031094407382818357248) ec70422_1646_1_379

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_407 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7737123400859219351784652800) ec70422_1646_1_389

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_412 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516700921888) ec70422_1646_1_386

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_419 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7737123400859219351784652800) ec70422_1646_1_407

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_426 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516700921888) ec70422_1646_1_412

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_427 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45642365268) ec70422_1646_1_398

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_428 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3689348814741910328400) ec70422_1646_1_405

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_430 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 77371031094407382818357248) ec70422_1646_1_406

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_436 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 77371031094407382818357248) ec70422_1646_1_430

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_439 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3689348814741910328400) ec70422_1646_1_428

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_440 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7737123400859219351784652800) ec70422_1646_1_419

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_441 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45642365268) ec70422_1646_1_427

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_446 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516700921888) ec70422_1646_1_426

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_457 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45642365268) ec70422_1646_1_441

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_462 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 77371031094407382818357248) ec70422_1646_1_436

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_464 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3689348814741910328400) ec70422_1646_1_439

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_486 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 77371031094407382818357248) ec70422_1646_1_462

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_487 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45642365268) ec70422_1646_1_457

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_512 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45642365268) ec70422_1646_1_487

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_1080 :
    Real → Real → (I : Type) → Fintype.{0} I → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec70422_1646_1_123 (ec70422_1646_1_1072 n K I ec_h0)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_1111 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3862684) ec70422_1646_1_356 (ec70422_1646_1_1100 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_1162 :
    Real → Real → (I : Type) → Fintype.{0} I → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3689348814741910328400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3689348814741910328400) ec70422_1646_1_351) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3689348814741910328400) ec70422_1646_1_351 (ec70422_1646_1_380 n) (ec70422_1646_1_1156 n K I ec_h0)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_1163 :
    Real → Real → (I : Type) → Fintype.{0} I → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516700921888) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516700921888) ec70422_1646_1_359) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516700921888) ec70422_1646_1_359 (ec70422_1646_1_859 n K I ec_h0) (ec70422_1646_1_1144 n K I ec_h0)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_1165 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 45642365268) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45642365268) ec70422_1646_1_427) :=
  fun (n K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 45642365268) ec70422_1646_1_427 (ec70422_1646_1_12 n) (ec70422_1646_1_1160 n K)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_1166 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 77371031094407382818357248) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 77371031094407382818357248) ec70422_1646_1_379) :=
  fun (n K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 77371031094407382818357248) ec70422_1646_1_379 (ec70422_1646_1_519 n) (ec70422_1646_1_1157 n K)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_1167 :
    Real → Real → (I : Type) → Fintype.{0} I → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7737123400859219351784652800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7737123400859219351784652800) ec70422_1646_1_389) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7737123400859219351784652800) ec70422_1646_1_389 (ec70422_1646_1_375 n) (ec70422_1646_1_1159 n K I ec_h0)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_1171 :
    Real → Real → (I : Type) → Fintype.{0} I → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3689348814741910328400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3689348814741910328400) ec70422_1646_1_392) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3689348814741910328400) ec70422_1646_1_392 (ec70422_1646_1_344 n) (ec70422_1646_1_1162 n K I ec_h0)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_1174 :
    Real → Real → (I : Type) → Fintype.{0} I → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7737123400859219351784652800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7737123400859219351784652800) ec70422_1646_1_407) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7737123400859219351784652800) ec70422_1646_1_407 (ec70422_1646_1_12 n) (ec70422_1646_1_1167 n K I ec_h0)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_1176 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 45642365268) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45642365268) ec70422_1646_1_441) :=
  fun (n K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 45642365268) ec70422_1646_1_441 (ec70422_1646_1_399 n) (ec70422_1646_1_1165 n K)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_1177 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 77371031094407382818357248) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 77371031094407382818357248) ec70422_1646_1_406) :=
  fun (n K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 77371031094407382818357248) ec70422_1646_1_406 (ec70422_1646_1_353 K) (ec70422_1646_1_1166 n K)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_1178 :
    Real → Real → (I : Type) → Fintype.{0} I → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516700921888) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516700921888) ec70422_1646_1_386) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516700921888) ec70422_1646_1_386 (ec70422_1646_1_685 n I ec_h0) (ec70422_1646_1_1163 n K I ec_h0)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_1181 :
    Real → Real → (I : Type) → Fintype.{0} I → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7737123400859219351784652800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7737123400859219351784652800) ec70422_1646_1_419) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7737123400859219351784652800) ec70422_1646_1_419 (ec70422_1646_1_87 K) (ec70422_1646_1_1174 n K I ec_h0)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_1190 :
    Real → Real → (I : Type) → Fintype.{0} I → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7737123400859219351784652800) ec70422_1646_1_440 (ec70422_1646_1_1181 n K I ec_h0)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_1192 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 77371031094407382818357248) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 77371031094407382818357248) ec70422_1646_1_430) :=
  fun (n K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 77371031094407382818357248) ec70422_1646_1_430 (ec70422_1646_1_375 n) (ec70422_1646_1_1177 n K)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_1203 :
    Real → Real → (I : Type) → Fintype.{0} I → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516700921888) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516700921888) ec70422_1646_1_412) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516700921888) ec70422_1646_1_412 (ec70422_1646_1_353 K) (ec70422_1646_1_1178 n K I ec_h0)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_1204 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 45642365268) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45642365268) ec70422_1646_1_457) :=
  fun (n K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 45642365268) ec70422_1646_1_457 (ec70422_1646_1_370 n) (ec70422_1646_1_1176 n K)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_1208 :
    Real → Real → (I : Type) → Fintype.{0} I → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3689348814741910328400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3689348814741910328400) ec70422_1646_1_405) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3689348814741910328400) ec70422_1646_1_405 (ec70422_1646_1_859 n K I ec_h0) (ec70422_1646_1_1171 n K I ec_h0)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_1210 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 77371031094407382818357248) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 77371031094407382818357248) ec70422_1646_1_436) :=
  fun (n K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 77371031094407382818357248) ec70422_1646_1_436 (ec70422_1646_1_12 n) (ec70422_1646_1_1192 n K)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_1212 :
    Real → Real → (I : Type) → Fintype.{0} I → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516700921888) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516700921888) ec70422_1646_1_426) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516700921888) ec70422_1646_1_426 (ec70422_1646_1_87 K) (ec70422_1646_1_1203 n K I ec_h0)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_1214 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 45642365268) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45642365268) ec70422_1646_1_487) :=
  fun (n K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 45642365268) ec70422_1646_1_487 (ec70422_1646_1_87 K) (ec70422_1646_1_1204 n K)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_1216 :
    Real → Real → (I : Type) → Fintype.{0} I → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835703278458516700921888) ec70422_1646_1_446 (ec70422_1646_1_1212 n K I ec_h0)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_1233 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (n K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45642365268) ec70422_1646_1_512 (ec70422_1646_1_1214 n K)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_1243 :
    Real → Real → (I : Type) → Fintype.{0} I → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3689348814741910328400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3689348814741910328400) ec70422_1646_1_428) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3689348814741910328400) ec70422_1646_1_428 (ec70422_1646_1_576 n) (ec70422_1646_1_1208 n K I ec_h0)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_1244 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 77371031094407382818357248) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 77371031094407382818357248) ec70422_1646_1_462) :=
  fun (n K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 77371031094407382818357248) ec70422_1646_1_462 (ec70422_1646_1_399 n) (ec70422_1646_1_1210 n K)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_1245 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (n K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 77371031094407382818357248) ec70422_1646_1_486 (ec70422_1646_1_1244 n K)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_1250 :
    Real → Real → (I : Type) → Fintype.{0} I → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3689348814741910328400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3689348814741910328400) ec70422_1646_1_439) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3689348814741910328400) ec70422_1646_1_439 (ec70422_1646_1_87 K) (ec70422_1646_1_1243 n K I ec_h0)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_1261 :
    Real → Real → (I : Type) → Fintype.{0} I → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3689348814741910328400) ec70422_1646_1_464 (ec70422_1646_1_1250 n K I ec_h0)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_1781 :
    Real → (I : Type) → Fintype.{0} I → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (n : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_992 n I ec_h0

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_1782 :
    Real → (I : Type) → Fintype.{0} I → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec70422_1646_1_13) :=
  fun (n : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_831 n I ec_h0

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_1786 :
    Real → (I : Type) → Fintype.{0} I → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) (nat_lit 1)) :=
  fun (n : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_712 n I ec_h0

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_1800 :
    Real → Real → (I : Type) → Fintype.{0} I → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec70422_1646_1_35) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1002 n K I ec_h0

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_1804 :
    Real → Real → (I : Type) → Fintype.{0} I → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_828 n K I ec_h0

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_1810 :
    Real → Real → (I : Type) → Fintype.{0} I → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1080 n K I ec_h0

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_4 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 86512) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_8 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 714080256) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_10 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 805306744) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_16 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_18 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 146031116308) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_21 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_25 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8788) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_28 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36784) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_31 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18208) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_34 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3492) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_37 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2359316) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_38 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3236) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_40 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_45 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_46 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 27090000) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_54 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_58 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456492) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_59 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_61 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3276820) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_63 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 930736592912384) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_78 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) ec70422_1919_1_45

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_79 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18208) ec70422_1919_1_31

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_80 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 930736592912384) ec70422_1919_1_63

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_81 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3492) ec70422_1919_1_34

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_82 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 86512) ec70422_1919_1_4

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_85 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36784) ec70422_1919_1_28

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_87 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3276820) ec70422_1919_1_61

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_88 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456492) ec70422_1919_1_58

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_91 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 714080256) ec70422_1919_1_8

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_92 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec70422_1919_1_21

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_93 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec70422_1919_1_54

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_94 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 805306744) ec70422_1919_1_10

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_95 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4456492) ec70422_1919_1_58 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4456492) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456492) ec70422_1919_1_58) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456492) ec70422_1919_1_58

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_97 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3236) ec70422_1919_1_38

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_98 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 146031116308) ec70422_1919_1_18

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_102 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec70422_1919_1_40

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_103 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8788) ec70422_1919_1_25 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8788) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8788) ec70422_1919_1_25) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8788) ec70422_1919_1_25

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_104 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) ec70422_1919_1_16

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_105 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) ec70422_1919_1_59

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_110 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8788) ec70422_1919_1_25

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_113 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2359316) ec70422_1919_1_37

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_115 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 27090000) ec70422_1919_1_46

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_123 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1919_1_93

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_129 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1919_1_93

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_133 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3276820) ec70422_1919_1_87

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_134 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 930736592912384) ec70422_1919_1_80

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_135 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18208) ec70422_1919_1_79

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_136 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3236) ec70422_1919_1_97

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_137 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3492) ec70422_1919_1_81

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_140 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8788) ec70422_1919_1_110

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_141 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) ec70422_1919_1_105

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_143 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2359316) ec70422_1919_1_113

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_144 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 714080256) ec70422_1919_1_91

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_146 :
    Nat :=
  ec70422_1919_1_129 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_147 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4456492) ec70422_1919_1_88 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4456492) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456492) ec70422_1919_1_88) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456492) ec70422_1919_1_88

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_149 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) ec70422_1919_1_104 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) ec70422_1919_1_104) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2724) ec70422_1919_1_104

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_150 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) ec70422_1919_1_104

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_151 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 27090000) ec70422_1919_1_115

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_152 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36784) ec70422_1919_1_85

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_153 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8788) ec70422_1919_1_110 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8788) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8788) ec70422_1919_1_110) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8788) ec70422_1919_1_110

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_154 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) ec70422_1919_1_78

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_155 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456492) ec70422_1919_1_88

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_156 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 86512) ec70422_1919_1_82

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_158 :
    Nat :=
  ec70422_1919_1_123 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_159 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec70422_1919_1_92

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_160 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 146031116308) ec70422_1919_1_98

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_161 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 805306744) ec70422_1919_1_94

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_162 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec70422_1919_1_102

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_166 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1919_1_159

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_169 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1919_1_133

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_170 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1919_1_162

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_171 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1919_1_140

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_172 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1919_1_160

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_173 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1919_1_154

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_175 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1919_1_160

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_176 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1919_1_155

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_180 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1919_1_134

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_182 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1919_1_150

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_184 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1919_1_162

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_185 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1919_1_133

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_186 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1919_1_134

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_188 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1919_1_144

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_191 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1919_1_159

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_192 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1919_1_144

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_193 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1919_1_150

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_198 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1919_1_143

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_203 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1919_1_154

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_207 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1919_1_140

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_208 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1919_1_143

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_210 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1919_1_155

omit [Fintype I] in
theorem ec70422_1919_1_212 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4456492) ec70422_1919_1_155) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4456492) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4456492) ec70422_1919_1_155 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456492) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456492) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4456492) ec70422_1919_1_155 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4456492) ec70422_1919_1_155

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_213 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36784) ec70422_1919_1_152

omit [Fintype I] in
theorem ec70422_1919_1_214 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) ec70422_1919_1_150), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec70422_1919_1_150 s ec70422_1919_1_150 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 2724) ec70422_1919_1_150

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_215 :
    Nat :=
  Nat.add (nat_lit 0) ec70422_1919_1_158

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_216 :
    Nat :=
  ec70422_1919_1_186 (nat_lit 1)

omit [Fintype I] in
theorem ec70422_1919_1_217 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) ec70422_1919_1_150) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec70422_1919_1_150 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2724) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2724) ec70422_1919_1_150 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1919_1_150 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 2724) ec70422_1919_1_150

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_218 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) ec70422_1919_1_150 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2724) ec70422_1919_1_150

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_219 :
    Nat :=
  ec70422_1919_1_193 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_220 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8788) ec70422_1919_1_140 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8788) ec70422_1919_1_140

omit [Fintype I] in
theorem ec70422_1919_1_222 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8788) ec70422_1919_1_140), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8788) ec70422_1919_1_140 s ec70422_1919_1_140 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 8788) ec70422_1919_1_140

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_223 :
    Nat :=
  ec70422_1919_1_173 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_224 :
    Nat :=
  ec70422_1919_1_208 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_226 :
    Nat :=
  ec70422_1919_1_171 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_228 :
    Nat :=
  ec70422_1919_1_192 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_229 :
    Nat :=
  ec70422_1919_1_207 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_231 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 27090000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 27090000) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 27090000) (nat_lit 1) ec70422_1919_1_76 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 27090000))

omit [Fintype I] in
theorem ec70422_1919_1_232 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8788) ec70422_1919_1_140) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8788) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8788) ec70422_1919_1_140 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8788) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8788) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8788) ec70422_1919_1_140 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1919_1_140 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 8788) ec70422_1919_1_140

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_233 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3236) ec70422_1919_1_136

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_234 :
    Nat :=
  ec70422_1919_1_188 (nat_lit 1)

omit [Fintype I] in
theorem ec70422_1919_1_235 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) ec70422_1919_1_150) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2724) ec70422_1919_1_150 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2724) ec70422_1919_1_150 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 2724) ec70422_1919_1_150 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2724) ec70422_1919_1_150 slots) k s → @LE.le.{0} Real Real.instLE x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 2724) ec70422_1919_1_150

omit [Fintype I] in
theorem ec70422_1919_1_238 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8788) ec70422_1919_1_140) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8788) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8788) ec70422_1919_1_140 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8788) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8788) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8788) ec70422_1919_1_140 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1919_1_140 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 8788) ec70422_1919_1_140

omit [Fintype I] in
theorem ec70422_1919_1_239 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8788) ec70422_1919_1_140) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8788) ec70422_1919_1_140 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8788) ec70422_1919_1_140 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 8788) ec70422_1919_1_140 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8788) ec70422_1919_1_140 slots) k Bool.true → @LT.lt.{0} Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 8788) ec70422_1919_1_140

omit [Fintype I] in
theorem ec70422_1919_1_240 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4456492) ec70422_1919_1_155) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4456492) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4456492) ec70422_1919_1_155 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456492) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456492) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4456492) ec70422_1919_1_155 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1919_1_155 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4456492) ec70422_1919_1_155

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_241 :
    Nat :=
  ec70422_1919_1_123 ec70422_1919_1_54

omit [Fintype I] in
theorem ec70422_1919_1_242 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) ec70422_1919_1_150) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec70422_1919_1_150 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2724) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2724) ec70422_1919_1_150 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1919_1_150 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 2724) ec70422_1919_1_150

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_243 :
    Nat :=
  ec70422_1919_1_176 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_244 :
    Nat :=
  ec70422_1919_1_166 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_245 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 86512) ec70422_1919_1_156

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_246 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3492) ec70422_1919_1_137

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_247 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4456492) ec70422_1919_1_155 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4456492) ec70422_1919_1_155

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_248 :
    Nat :=
  ec70422_1919_1_180 (nat_lit 1)

omit [Fintype I] in
theorem ec70422_1919_1_250 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4456492) ec70422_1919_1_155) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4456492) ec70422_1919_1_155 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4456492) ec70422_1919_1_155 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 4456492) ec70422_1919_1_155 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4456492) ec70422_1919_1_155 slots) k Bool.true → @LT.lt.{0} Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4456492) ec70422_1919_1_155

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_251 :
    Nat :=
  ec70422_1919_1_170 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_252 :
    Nat :=
  ec70422_1919_1_182 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_253 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) (nat_lit 1) ec70422_1919_1_76 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944))

omit [Fintype I] in
theorem ec70422_1919_1_254 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4456492) ec70422_1919_1_155) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4456492) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4456492) ec70422_1919_1_155 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456492) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456492) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4456492) ec70422_1919_1_155 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1919_1_155 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4456492) ec70422_1919_1_155

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_255 :
    Nat :=
  ec70422_1919_1_210 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_256 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 27090000) ec70422_1919_1_151

omit [Fintype I] in
theorem ec70422_1919_1_258 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) ec70422_1919_1_150) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec70422_1919_1_150 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2724) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec70422_1919_1_150 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 2724) ec70422_1919_1_150

omit [Fintype I] in
theorem ec70422_1919_1_259 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8788) ec70422_1919_1_140) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8788) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8788) ec70422_1919_1_140 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8788) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8788) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8788) ec70422_1919_1_140 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 8788) ec70422_1919_1_140

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_260 :
    Nat :=
  ec70422_1919_1_172 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_261 :
    Nat :=
  ec70422_1919_1_184 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_262 :
    Nat :=
  ec70422_1919_1_185 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_263 :
    Nat :=
  ec70422_1919_1_198 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_264 :
    Nat :=
  ec70422_1919_1_175 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_265 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 805306744) ec70422_1919_1_161

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_266 :
    Nat :=
  ec70422_1919_1_203 (nat_lit 1)

omit [Fintype I] in
theorem ec70422_1919_1_267 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4456492) ec70422_1919_1_155), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4456492) ec70422_1919_1_155 s ec70422_1919_1_155 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4456492) ec70422_1919_1_155

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_268 :
    Nat :=
  ec70422_1919_1_191 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_269 :
    Nat :=
  Nat.mul (nat_lit 10) ec70422_1919_1_146

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_270 :
    Nat :=
  ec70422_1919_1_169 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_273 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1919_1_256

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_274 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1919_1_233

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_279 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1919_1_256

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_281 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1919_1_233

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_284 :
    Nat :=
  Nat.mul (nat_lit 425) ec70422_1919_1_228

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_285 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36784) ec70422_1919_1_213

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_286 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 86512) ec70422_1919_1_245

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_287 :
    Nat :=
  ec70422_1919_1_208 ec70422_1919_1_37

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_289 :
    Nat :=
  ec70422_1919_1_198 ec70422_1919_1_37

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_290 :
    Nat :=
  ec70422_1919_1_185 ec70422_1919_1_61

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_291 :
    Nat :=
  ec70422_1919_1_203 ec70422_1919_1_45

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_292 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 146031116308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 146031116308) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 146031116308) (nat_lit 1) ec70422_1919_1_125 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 146031116308))

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_293 :
    Nat :=
  Nat.mul (nat_lit 10) ec70422_1919_1_243

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_294 :
    Nat :=
  Nat.mul (nat_lit 69) ec70422_1919_1_261

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_295 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4456492) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456492) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456492) (nat_lit 1) ec70422_1919_1_125 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4456492))

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_296 :
    Nat :=
  ec70422_1919_1_175 ec70422_1919_1_18

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_297 :
    Nat :=
  Nat.mul (nat_lit 524293) ec70422_1919_1_255

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_298 :
    Nat :=
  ec70422_1919_1_207 ec70422_1919_1_25

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_299 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 86512) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 86512) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 86512) (nat_lit 1) ec70422_1919_1_125 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 86512))

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_300 :
    Nat :=
  Nat.mul (nat_lit 425) ec70422_1919_1_219

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_301 :
    Nat :=
  ec70422_1919_1_279 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_302 :
    Nat :=
  ec70422_1919_1_180 ec70422_1919_1_63

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_303 :
    Nat :=
  ec70422_1919_1_170 ec70422_1919_1_40

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_304 :
    Nat :=
  Nat.mul (nat_lit 1173) ec70422_1919_1_226

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_305 :
    Nat :=
  ec70422_1919_1_192 ec70422_1919_1_8

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_306 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36784) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36784) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36784) (nat_lit 1) ec70422_1919_1_125 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 36784))

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_307 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) (nat_lit 1) ec70422_1919_1_125 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076))

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_308 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 52) (nat_lit 1) ec70422_1919_1_125 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 52))

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_310 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2359316) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2359316) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2359316) (nat_lit 1) ec70422_1919_1_125 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2359316))

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_311 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec70422_1919_1_243

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_312 :
    Nat :=
  ec70422_1919_1_184 ec70422_1919_1_40

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_313 :
    Nat :=
  Nat.add (nat_lit 0) ec70422_1919_1_234

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_314 :
    Nat :=
  Nat.mul (nat_lit 524293) ec70422_1919_1_234

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_316 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18208) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18208) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18208) (nat_lit 1) ec70422_1919_1_125 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 18208))

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_317 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3276820) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3276820) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3276820) (nat_lit 1) ec70422_1919_1_125 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3276820))

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_319 :
    Nat :=
  ec70422_1919_1_186 ec70422_1919_1_63

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_322 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8788) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8788) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8788) (nat_lit 1) ec70422_1919_1_125 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8788))

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_326 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) (nat_lit 1) ec70422_1919_1_125 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44))

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_327 :
    Nat :=
  ec70422_1919_1_166 ec70422_1919_1_21

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_328 :
    Nat :=
  ec70422_1919_1_173 ec70422_1919_1_45

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_329 :
    Nat :=
  ec70422_1919_1_169 ec70422_1919_1_61

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_331 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec70422_1919_1_260

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_332 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2724) (nat_lit 1) ec70422_1919_1_125 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2724))

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_334 :
    Nat :=
  Nat.mul (nat_lit 1173) ec70422_1919_1_229

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_335 :
    Nat :=
  ec70422_1919_1_193 ec70422_1919_1_16

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_336 :
    Nat :=
  ec70422_1919_1_182 ec70422_1919_1_16

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_337 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 805306744) ec70422_1919_1_265

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_338 :
    Nat :=
  Nat.mul (nat_lit 1173) ec70422_1919_1_248

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_340 :
    Nat :=
  Nat.add (nat_lit 0) ec70422_1919_1_216

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_341 :
    Nat :=
  Nat.mul (nat_lit 256) ec70422_1919_1_268

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_342 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) (nat_lit 1) ec70422_1919_1_125 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5776))

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_343 :
    Nat :=
  ec70422_1919_1_273 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_344 :
    Nat :=
  ec70422_1919_1_210 ec70422_1919_1_58

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_346 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 714080256) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 714080256) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 714080256) (nat_lit 1) ec70422_1919_1_125 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 714080256))

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_347 :
    Nat :=
  Nat.mul (nat_lit 425) ec70422_1919_1_252

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_348 :
    Nat :=
  Nat.mul (nat_lit 524293) ec70422_1919_1_263

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_349 :
    Nat :=
  ec70422_1919_1_171 ec70422_1919_1_25

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_350 :
    Nat :=
  ec70422_1919_1_191 ec70422_1919_1_21

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_351 :
    Nat :=
  ec70422_1919_1_172 ec70422_1919_1_18

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_352 :
    Nat :=
  ec70422_1919_1_281 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_354 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 930736592912384) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 930736592912384) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 930736592912384) (nat_lit 1) ec70422_1919_1_125 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 930736592912384))

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_355 :
    Nat :=
  Nat.mul (nat_lit 34360262661) ec70422_1919_1_216

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_356 :
    Nat :=
  Nat.mul (nat_lit 524293) ec70422_1919_1_262

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_357 :
    Nat :=
  ec70422_1919_1_176 ec70422_1919_1_58

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_358 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3492) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3492) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3492) (nat_lit 1) ec70422_1919_1_125 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3492))

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_359 :
    Nat :=
  ec70422_1919_1_274 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_362 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3236) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3236) (nat_lit 1) ec70422_1919_1_125 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3236))

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_363 :
    Nat :=
  ec70422_1919_1_188 ec70422_1919_1_8

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_364 :
    Nat :=
  Nat.mul (nat_lit 524293) ec70422_1919_1_260

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_366 :
    Nat → Nat :=
  Nat.add ec70422_1919_1_347

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_372 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9)) ec70422_1919_1_215

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_379 :
    Nat :=
  ec70422_1919_1_273 ec70422_1919_1_46

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_380 :
    Nat :=
  ec70422_1919_1_185 ec70422_1919_1_87

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_381 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 86512) ec70422_1919_1_286

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_382 :
    Nat :=
  ec70422_1919_1_198 ec70422_1919_1_113

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_383 :
    Nat :=
  ec70422_1919_1_210 ec70422_1919_1_88

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_386 :
    Nat :=
  ec70422_1919_1_180 ec70422_1919_1_80

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_389 :
    Nat :=
  Nat.mul (nat_lit 512) ec70422_1919_1_349

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_390 :
    Nat :=
  ec70422_1919_1_166 ec70422_1919_1_92

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_392 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 805306744) ec70422_1919_1_337

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_393 :
    Nat :=
  Nat.mul (nat_lit 100) ec70422_1919_1_303

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_394 :
    Nat :=
  ec70422_1919_1_176 ec70422_1919_1_88

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_395 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36784) ec70422_1919_1_285

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_396 :
    Nat :=
  ec70422_1919_1_208 ec70422_1919_1_113

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_398 :
    Nat :=
  Nat.mul (nat_lit 69) ec70422_1919_1_327

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_399 :
    Nat :=
  Nat.mul (nat_lit 2147483648) ec70422_1919_1_302

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_400 :
    Nat :=
  ec70422_1919_1_203 ec70422_1919_1_78

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_401 :
    Nat :=
  ec70422_1919_1_184 ec70422_1919_1_102

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_402 :
    Nat :=
  ec70422_1919_1_172 ec70422_1919_1_98

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_403 :
    Nat :=
  Nat.mul (nat_lit 262144) ec70422_1919_1_305

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_404 :
    Nat :=
  ec70422_1919_1_186 ec70422_1919_1_80

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_405 :
    Nat :=
  Nat.mul (nat_lit 12800) ec70422_1919_1_343

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_406 :
    Nat :=
  ec70422_1919_1_173 ec70422_1919_1_78

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_407 :
    Nat :=
  ec70422_1919_1_169 ec70422_1919_1_87

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_409 :
    Nat :=
  ec70422_1919_1_171 ec70422_1919_1_110

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_412 :
    Nat :=
  ec70422_1919_1_188 ec70422_1919_1_91

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_414 :
    Nat :=
  Nat.mul (nat_lit 32768) ec70422_1919_1_296

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_415 :
    Nat :=
  Nat.mul (nat_lit 32768) ec70422_1919_1_329

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_416 :
    Nat :=
  ec70422_1919_1_170 ec70422_1919_1_102

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_417 :
    Nat :=
  Nat.mul (nat_lit 32768) ec70422_1919_1_287

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_418 :
    Nat :=
  ec70422_1919_1_207 ec70422_1919_1_110

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_419 :
    Nat :=
  ec70422_1919_1_193 ec70422_1919_1_104

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_421 :
    Nat :=
  Nat.mul (nat_lit 297) ec70422_1919_1_359

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_422 :
    Nat :=
  ec70422_1919_1_274 ec70422_1919_1_38

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_423 :
    Nat :=
  ec70422_1919_1_279 ec70422_1919_1_46

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_424 :
    Nat :=
  ec70422_1919_1_191 ec70422_1919_1_92

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_425 :
    Nat :=
  ec70422_1919_1_281 ec70422_1919_1_38

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_426 :
    Nat :=
  Nat.mul (nat_lit 594) ec70422_1919_1_291

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_427 :
    Nat :=
  ec70422_1919_1_192 ec70422_1919_1_91

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_428 :
    Nat :=
  ec70422_1919_1_182 ec70422_1919_1_104

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_429 :
    Nat :=
  ec70422_1919_1_175 ec70422_1919_1_98

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_430 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 44301695)) ec70422_1919_1_313

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_433 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 805306744) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 805306744) (nat_lit 1)) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 805306744) (nat_lit 1) (ec70422_1919_1_221 n) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 805306744))

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_435 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 143623437940223)) ec70422_1919_1_340

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_439 :
    Nat :=
  ec70422_1919_1_281 ec70422_1919_1_97

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_440 :
    Nat :=
  Nat.mul (nat_lit 512) ec70422_1919_1_404

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_442 :
    Nat :=
  Nat.mul (nat_lit 65536) ec70422_1919_1_429

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_444 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36784) ec70422_1919_1_395

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_445 :
    Nat :=
  ec70422_1919_1_279 ec70422_1919_1_115

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_446 :
    Nat :=
  Nat.mul (nat_lit 8) ec70422_1919_1_407

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_447 :
    Nat :=
  Nat.mul (nat_lit 128) ec70422_1919_1_412

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_449 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 805306744) ec70422_1919_1_392

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_450 :
    Nat :=
  Nat.mul (nat_lit 594) ec70422_1919_1_390

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_451 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 86512) ec70422_1919_1_381

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_452 :
    Nat :=
  Nat.mul (nat_lit 100) ec70422_1919_1_424

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_456 :
    Nat :=
  ec70422_1919_1_273 ec70422_1919_1_115

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_457 :
    Nat :=
  Nat.mul (nat_lit 128) ec70422_1919_1_419

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_458 :
    Nat :=
  Nat.mul (nat_lit 69) ec70422_1919_1_423

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_459 :
    Nat :=
  ec70422_1919_1_274 ec70422_1919_1_97

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_461 :
    Nat :=
  Nat.mul (nat_lit 256) ec70422_1919_1_406

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_462 :
    Nat :=
  Nat.mul (nat_lit 65536) ec70422_1919_1_383

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_463 :
    Nat :=
  Nat.mul (nat_lit 512) ec70422_1919_1_418

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_464 :
    Nat :=
  Nat.mul (nat_lit 64) ec70422_1919_1_386

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_465 :
    Nat :=
  Nat.mul (nat_lit 32768) ec70422_1919_1_394

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_468 :
    Nat :=
  Nat.mul (nat_lit 20493) ec70422_1919_1_423

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_471 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) ec70422_1919_1_59) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 52) ec70422_1919_1_59 n ec70422_1919_1_308

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_473 :
    Nat :=
  ec70422_1919_1_279 ec70422_1919_1_151

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_475 :
    Nat :=
  ec70422_1919_1_274 ec70422_1919_1_136

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_476 :
    Nat :=
  Nat.mul (nat_lit 1) ec70422_1919_1_459

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_478 :
    Nat :=
  ec70422_1919_1_281 ec70422_1919_1_136

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_480 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 805306744) ec70422_1919_1_449

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_481 :
    Nat :=
  ec70422_1919_1_273 ec70422_1919_1_151

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_482 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36784) ec70422_1919_1_444

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_483 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 86512) ec70422_1919_1_451

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_490 :
    Nat :=
  Nat.mul (nat_lit 100) ec70422_1919_1_481

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_491 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 86512) ec70422_1919_1_483

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_493 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 805306744) ec70422_1919_1_480

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_495 :
    Nat :=
  Nat.mul (nat_lit 1) ec70422_1919_1_473

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_497 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36784) ec70422_1919_1_482

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_498 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 714080256) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 714080256) ec70422_1919_1_8) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 714080256) ec70422_1919_1_8 (ec70422_1919_1_55 n) ec70422_1919_1_346

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_499 :
    Nat :=
  Nat.mul (nat_lit 128) ec70422_1919_1_478

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_500 :
    Nat :=
  Nat.add ec70422_1919_1_269 ec70422_1919_1_241

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_503 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8788) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8788) ec70422_1919_1_25) :=
  fun (n : Real) ↦ ec70422_1919_1_103 (ec70422_1919_1_5 n) ec70422_1919_1_322

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_509 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec70422_1919_1_21) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) ec70422_1919_1_21 ec70422_1919_1_125 ec70422_1919_1_253

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_511 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 27090000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 27090000) ec70422_1919_1_46) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 27090000) ec70422_1919_1_46 ec70422_1919_1_125 ec70422_1919_1_231

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_516 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3236) ec70422_1919_1_38) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3236) ec70422_1919_1_38 ec70422_1919_1_67 ec70422_1919_1_362

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_528 :
    Nat :=
  Nat.add ec70422_1919_1_266 ec70422_1919_1_328

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_540 :
    Nat :=
  Nat.add ec70422_1919_1_344 ec70422_1919_1_293

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_553 :
    Nat :=
  Nat.add ec70422_1919_1_357 ec70422_1919_1_311

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_558 :
    Nat :=
  Nat.add ec70422_1919_1_351 ec70422_1919_1_331

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_563 :
    Nat :=
  ec70422_1919_1_64 ec70422_1919_1_528

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_565 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3492) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3492) ec70422_1919_1_34) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3492) ec70422_1919_1_34 ec70422_1919_1_211 ec70422_1919_1_358

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_566 :
    Nat :=
  Nat.add ec70422_1919_1_428 ec70422_1919_1_335

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_568 :
    Nat :=
  Nat.add ec70422_1919_1_409 ec70422_1919_1_298

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_570 :
    Nat :=
  Nat.add ec70422_1919_1_312 ec70422_1919_1_416

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_578 :
    Nat :=
  Nat.add ec70422_1919_1_399 ec70422_1919_1_355

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_579 :
    Nat :=
  Nat.add ec70422_1919_1_414 ec70422_1919_1_364

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_580 :
    Nat :=
  Nat.add ec70422_1919_1_396 ec70422_1919_1_289

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_584 :
    Nat :=
  Nat.add ec70422_1919_1_415 ec70422_1919_1_356

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_585 :
    Nat :=
  Nat.add ec70422_1919_1_427 ec70422_1919_1_363

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_586 :
    Nat :=
  Nat.add ec70422_1919_1_417 ec70422_1919_1_348

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_587 :
    Nat :=
  Nat.add ec70422_1919_1_403 ec70422_1919_1_314

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_589 :
    Nat :=
  Nat.add ec70422_1919_1_294 ec70422_1919_1_393

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_591 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 805306744) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 805306744) ec70422_1919_1_10) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 805306744) ec70422_1919_1_10 ec70422_1919_1_125 (ec70422_1919_1_433 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_598 :
    Nat :=
  Nat.add ec70422_1919_1_338 ec70422_1919_1_440

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_600 :
    Nat :=
  ec70422_1919_1_366 ec70422_1919_1_457

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_606 :
    Nat :=
  Nat.add ec70422_1919_1_359 ec70422_1919_1_439

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_607 :
    Nat :=
  Nat.add ec70422_1919_1_446 ec70422_1919_1_290

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_610 :
    Nat :=
  Nat.add ec70422_1919_1_450 ec70422_1919_1_341

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_612 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36784) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36784) ec70422_1919_1_28) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36784) ec70422_1919_1_28 (ec70422_1919_1_288 n) ec70422_1919_1_306

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_613 :
    Nat :=
  Nat.add ec70422_1919_1_304 ec70422_1919_1_463

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_616 :
    Nat :=
  Nat.add ec70422_1919_1_284 ec70422_1919_1_447

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_618 :
    Nat :=
  Nat.add ec70422_1919_1_464 ec70422_1919_1_319

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_619 :
    Nat :=
  ec70422_1919_1_47 ec70422_1919_1_568

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_620 :
    Nat :=
  ec70422_1919_1_47 ec70422_1919_1_578

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_622 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 33554431)) ec70422_1919_1_585

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_624 :
    Nat :=
  ec70422_1919_1_11 ec70422_1919_1_570

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_625 :
    Nat :=
  ec70422_1919_1_32 ec70422_1919_1_566

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_628 :
    Nat :=
  ec70422_1919_1_32 ec70422_1919_1_587

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_629 :
    Nat :=
  ec70422_1919_1_44 ec70422_1919_1_580

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_630 :
    Nat :=
  Nat.add ec70422_1919_1_398 ec70422_1919_1_452

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_631 :
    Nat :=
  Nat.add ec70422_1919_1_468 ec70422_1919_1_405

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_642 :
    Nat :=
  Nat.add ec70422_1919_1_426 ec70422_1919_1_461

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_645 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1099511627775)) ec70422_1919_1_618

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_647 :
    Nat :=
  ec70422_1919_1_11 ec70422_1919_1_610

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_648 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 262143)) ec70422_1919_1_616

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_650 :
    Nat :=
  ec70422_1919_1_32 ec70422_1919_1_606

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_652 :
    Nat :=
  ec70422_1919_1_44 ec70422_1919_1_607

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_654 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 137438953471)) ec70422_1919_1_598

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_657 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3236) ec70422_1919_1_97) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3236) ec70422_1919_1_97 ec70422_1919_1_72 ec70422_1919_1_516

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_661 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 27090000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 27090000) ec70422_1919_1_115) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 27090000) ec70422_1919_1_115 ec70422_1919_1_68 ec70422_1919_1_511

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_664 :
    Nat :=
  Nat.add ec70422_1919_1_495 ec70422_1919_1_301

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_666 :
    Nat :=
  ec70422_1919_1_64 ec70422_1919_1_630

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_668 :
    Nat :=
  ec70422_1919_1_11 ec70422_1919_1_631

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_671 :
    Nat :=
  Nat.add ec70422_1919_1_421 ec70422_1919_1_499

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_673 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 805306744) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 805306744) ec70422_1919_1_94) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 805306744) ec70422_1919_1_94 n (ec70422_1919_1_591 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_680 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4456492) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456492) ec70422_1919_1_58) :=
  fun (n : Real) ↦ ec70422_1919_1_95 (ec70422_1919_1_486 n) ec70422_1919_1_295

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_681 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 146031116308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 146031116308) ec70422_1919_1_18) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 146031116308) ec70422_1919_1_18 (ec70422_1919_1_484 n) ec70422_1919_1_292

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_687 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec70422_1919_1_54) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) ec70422_1919_1_54 ec70422_1919_1_502 ec70422_1919_1_326

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_691 :
    Nat :=
  Nat.add ec70422_1919_1_476 ec70422_1919_1_475

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_695 :
    Nat :=
  Nat.add ec70422_1919_1_458 ec70422_1919_1_490

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_696 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4456492) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456492) ec70422_1919_1_58) :=
  fun (n : Real) ↦ ec70422_1919_1_95 (ec70422_1919_1_494 n) ec70422_1919_1_295

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_699 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 930736592912384) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 930736592912384) ec70422_1919_1_63) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 930736592912384) ec70422_1919_1_63 (ec70422_1919_1_506 n) ec70422_1919_1_354

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_700 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18208) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18208) ec70422_1919_1_31) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18208) ec70422_1919_1_31 (ec70422_1919_1_515 n) ec70422_1919_1_316

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_701 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3276820) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3276820) ec70422_1919_1_61) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3276820) ec70422_1919_1_61 (ec70422_1919_1_515 n) ec70422_1919_1_317

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_706 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 86512) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 86512) ec70422_1919_1_4) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 86512) ec70422_1919_1_4 ec70422_1919_1_519 ec70422_1919_1_299

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_707 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2359316) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2359316) ec70422_1919_1_37) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2359316) ec70422_1919_1_37 (ec70422_1919_1_531 n) ec70422_1919_1_310

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_708 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8788) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8788) ec70422_1919_1_25) :=
  ec70422_1919_1_103 ec70422_1919_1_534 ec70422_1919_1_322

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_710 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec70422_1919_1_40) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) ec70422_1919_1_40 ec70422_1919_1_530 ec70422_1919_1_307

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_715 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) ec70422_1919_1_45) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) ec70422_1919_1_45 ec70422_1919_1_519 ec70422_1919_1_342

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_717 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) ec70422_1919_1_16) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2724) ec70422_1919_1_16 ec70422_1919_1_520 ec70422_1919_1_332

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_720 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 12799)) ec70422_1919_1_695

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_721 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) ec70422_1919_1_105) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 52) ec70422_1919_1_105 (ec70422_1919_1_434 n) (ec70422_1919_1_471 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_724 :
    Nat :=
  Nat.add ec70422_1919_1_442 ec70422_1919_1_558

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_727 :
    Nat :=
  Nat.add ec70422_1919_1_462 ec70422_1919_1_553

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_729 :
    Nat :=
  ec70422_1919_1_44 ec70422_1919_1_724

omit [Fintype I] in
theorem ec70422_1919_1_732 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec70422_1919_1_93 ec70422_1919_1_687 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec70422_1919_1_93 ec70422_1919_1_687) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1919_1_93 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 44) ec70422_1919_1_93 ec70422_1919_1_687

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_733 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec70422_1919_1_93 ec70422_1919_1_687

omit [Fintype I] in
theorem ec70422_1919_1_734 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec70422_1919_1_93 ec70422_1919_1_687 ec70422_1919_1_93 ec70422_1919_1_687 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 44) ec70422_1919_1_93 ec70422_1919_1_687

omit [Fintype I] in
theorem ec70422_1919_1_735 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec70422_1919_1_93 ec70422_1919_1_687 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec70422_1919_1_93 ec70422_1919_1_687) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1919_1_93 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 44) ec70422_1919_1_93 ec70422_1919_1_687

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_736 :
    Nat :=
  Nat.add ec70422_1919_1_430 ec70422_1919_1_622

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_740 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 27090000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 27090000) ec70422_1919_1_151) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 27090000) ec70422_1919_1_151 ec70422_1919_1_66 ec70422_1919_1_661

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_741 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3236) ec70422_1919_1_136) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3236) ec70422_1919_1_136 ec70422_1919_1_65 ec70422_1919_1_657

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_742 :
    Nat :=
  Nat.add ec70422_1919_1_435 ec70422_1919_1_645

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_744 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3276820) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3276820) ec70422_1919_1_87) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3276820) ec70422_1919_1_87 (ec70422_1919_1_55 n) (ec70422_1919_1_701 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_745 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18208) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18208) ec70422_1919_1_79) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18208) ec70422_1919_1_79 (ec70422_1919_1_55 n) (ec70422_1919_1_700 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_747 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 930736592912384) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 930736592912384) ec70422_1919_1_80) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 930736592912384) ec70422_1919_1_80 (ec70422_1919_1_5 n) (ec70422_1919_1_699 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_748 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 52) ec70422_1919_1_141 (ec70422_1919_1_721 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_751 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) ec70422_1919_1_104) :=
  fun (n : Real) ↦ ec70422_1919_1_149 (ec70422_1919_1_55 n) ec70422_1919_1_717

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_752 :
    Nat :=
  Nat.add ec70422_1919_1_664 ec70422_1919_1_456

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_753 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8788) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8788) ec70422_1919_1_110) :=
  fun (n : Real) ↦ ec70422_1919_1_153 ec70422_1919_1_534 (ec70422_1919_1_503 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_756 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 714080256) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 714080256) ec70422_1919_1_91) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 714080256) ec70422_1919_1_91 ec70422_1919_1_520 (ec70422_1919_1_498 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_759 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8788) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8788) ec70422_1919_1_110) :=
  ec70422_1919_1_153 ec70422_1919_1_68 ec70422_1919_1_708

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_760 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) ec70422_1919_1_78) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) ec70422_1919_1_78 ec70422_1919_1_65 ec70422_1919_1_715

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_761 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) ec70422_1919_1_104) :=
  ec70422_1919_1_149 ec70422_1919_1_67 ec70422_1919_1_717

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_762 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec70422_1919_1_102) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) ec70422_1919_1_102 ec70422_1919_1_66 ec70422_1919_1_710

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_763 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec70422_1919_1_92) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) ec70422_1919_1_92 ec70422_1919_1_530 ec70422_1919_1_509

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_764 :
    Nat :=
  Nat.add ec70422_1919_1_691 ec70422_1919_1_425

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_768 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1279999)) ec70422_1919_1_752

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_772 :
    Nat :=
  ec70422_1919_1_32 ec70422_1919_1_764

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_774 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3492) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3492) ec70422_1919_1_81) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3492) ec70422_1919_1_81 ec70422_1919_1_519 ec70422_1919_1_565

omit [Fintype I] in
theorem ec70422_1919_1_777 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3276820) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3276820) ec70422_1919_1_133 (ec70422_1919_1_744 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3276820) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3276820) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3276820) ec70422_1919_1_133 (ec70422_1919_1_744 n) d t :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 3276820) ec70422_1919_1_133 (ec70422_1919_1_744 n)

omit [Fintype I] in
theorem ec70422_1919_1_778 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 930736592912384) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 930736592912384) ec70422_1919_1_134 (ec70422_1919_1_747 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 930736592912384) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 930736592912384) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 930736592912384) ec70422_1919_1_134 (ec70422_1919_1_747 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1919_1_134 d) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 930736592912384) ec70422_1919_1_134 (ec70422_1919_1_747 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_779 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3276820) ec70422_1919_1_133 (ec70422_1919_1_744 n)

omit [Fintype I] in
theorem ec70422_1919_1_780 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 930736592912384) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 930736592912384) ec70422_1919_1_134 (ec70422_1919_1_747 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 930736592912384) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 930736592912384) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 930736592912384) ec70422_1919_1_134 (ec70422_1919_1_747 n)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1919_1_134 d) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 930736592912384) ec70422_1919_1_134 (ec70422_1919_1_747 n)

omit [Fintype I] in
theorem ec70422_1919_1_781 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3276820) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3276820) ec70422_1919_1_133 (ec70422_1919_1_744 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3276820) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3276820) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3276820) ec70422_1919_1_133 (ec70422_1919_1_744 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1919_1_133 d) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 3276820) ec70422_1919_1_133 (ec70422_1919_1_744 n)

omit [Fintype I] in
theorem ec70422_1919_1_782 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3236) ec70422_1919_1_233 ec70422_1919_1_741 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3236) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3236) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3236) ec70422_1919_1_233 ec70422_1919_1_741) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1919_1_233 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 3236) ec70422_1919_1_233 ec70422_1919_1_741

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_783 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36784) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36784) ec70422_1919_1_85) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36784) ec70422_1919_1_85 ec70422_1919_1_520 (ec70422_1919_1_612 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_785 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18208) ec70422_1919_1_135 (ec70422_1919_1_745 n)

omit [Fintype I] in
theorem ec70422_1919_1_786 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3236) ec70422_1919_1_233 ec70422_1919_1_741 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3236) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3236) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3236) ec70422_1919_1_233 ec70422_1919_1_741) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1919_1_233 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 3236) ec70422_1919_1_233 ec70422_1919_1_741

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_787 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 27090000) ec70422_1919_1_256 ec70422_1919_1_740

omit [Fintype I] in
theorem ec70422_1919_1_788 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3236) ec70422_1919_1_233 ec70422_1919_1_741 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3236) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3236) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3236) ec70422_1919_1_233 ec70422_1919_1_741 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 3236) ec70422_1919_1_233 ec70422_1919_1_741

omit [Fintype I] in
theorem ec70422_1919_1_789 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 27090000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 27090000) ec70422_1919_1_256 ec70422_1919_1_740 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 27090000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 27090000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 27090000) ec70422_1919_1_256 ec70422_1919_1_740) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1919_1_256 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 27090000) ec70422_1919_1_256 ec70422_1919_1_740

omit [Fintype I] in
theorem ec70422_1919_1_791 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 930736592912384) ec70422_1919_1_134 (ec70422_1919_1_747 n) ec70422_1919_1_134 (ec70422_1919_1_747 n) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 930736592912384) ec70422_1919_1_134 (ec70422_1919_1_747 n)

omit [Fintype I] in
theorem ec70422_1919_1_792 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3276820) ec70422_1919_1_133 (ec70422_1919_1_744 n) ec70422_1919_1_133 (ec70422_1919_1_744 n) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 3276820) ec70422_1919_1_133 (ec70422_1919_1_744 n)

omit [Fintype I] in
theorem ec70422_1919_1_793 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 930736592912384) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 930736592912384) ec70422_1919_1_134 (ec70422_1919_1_747 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 930736592912384) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 930736592912384) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 930736592912384) ec70422_1919_1_134 (ec70422_1919_1_747 n) d t :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 930736592912384) ec70422_1919_1_134 (ec70422_1919_1_747 n)

omit [Fintype I] in
theorem ec70422_1919_1_794 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3276820) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3276820) ec70422_1919_1_133 (ec70422_1919_1_744 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3276820) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3276820) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3276820) ec70422_1919_1_133 (ec70422_1919_1_744 n)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1919_1_133 d) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 3276820) ec70422_1919_1_133 (ec70422_1919_1_744 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_797 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 930736592912384) ec70422_1919_1_134 (ec70422_1919_1_747 n)

omit [Fintype I] in
theorem ec70422_1919_1_798 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 27090000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 27090000) ec70422_1919_1_256 ec70422_1919_1_740 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 27090000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 27090000) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 27090000) ec70422_1919_1_256 ec70422_1919_1_740 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 27090000) ec70422_1919_1_256 ec70422_1919_1_740

omit [Fintype I] in
theorem ec70422_1919_1_800 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 27090000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 27090000) ec70422_1919_1_256 ec70422_1919_1_740 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 27090000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 27090000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 27090000) ec70422_1919_1_256 ec70422_1919_1_740) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1919_1_256 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 27090000) ec70422_1919_1_256 ec70422_1919_1_740

omit [Fintype I] in
theorem ec70422_1919_1_801 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3236) ec70422_1919_1_233 ec70422_1919_1_741 ec70422_1919_1_233 ec70422_1919_1_741 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 3236) ec70422_1919_1_233 ec70422_1919_1_741

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_802 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3236) ec70422_1919_1_233 ec70422_1919_1_741

omit [Fintype I] in
theorem ec70422_1919_1_804 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 27090000) ec70422_1919_1_256 ec70422_1919_1_740 ec70422_1919_1_256 ec70422_1919_1_740 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 27090000) ec70422_1919_1_256 ec70422_1919_1_740

omit [Fintype I] in
theorem ec70422_1919_1_805 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 714080256) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 714080256) ec70422_1919_1_144 (ec70422_1919_1_756 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 714080256) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 714080256) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 714080256) ec70422_1919_1_144 (ec70422_1919_1_756 n) d t :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 714080256) ec70422_1919_1_144 (ec70422_1919_1_756 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_806 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 714080256) ec70422_1919_1_144 (ec70422_1919_1_756 n)

omit [Fintype I] in
theorem ec70422_1919_1_807 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 714080256) ec70422_1919_1_144 (ec70422_1919_1_756 n) ec70422_1919_1_144 (ec70422_1919_1_756 n) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 714080256) ec70422_1919_1_144 (ec70422_1919_1_756 n)

omit [Fintype I] in
theorem ec70422_1919_1_811 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70422_1919_1_802 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70422_1919_1_802 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec70422_1919_1_802

omit [Fintype I] in
theorem ec70422_1919_1_812 :
    ∀ (n : Real) (k : Nat) (s : Bool) (n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1919_1_797 n) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1919_1_797 n) (Nat.mul (Nat.succ n_1) k) s :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec70422_1919_1_797 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_813 :
    Nat :=
  Nat.add ec70422_1919_1_613 ec70422_1919_1_619

omit [Fintype I] in
theorem ec70422_1919_1_815 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec70422_1919_1_787 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec70422_1919_1_787 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec70422_1919_1_787

omit [Fintype I] in
theorem ec70422_1919_1_816 :
    ∀ (n x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1919_1_797 n) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1919_1_797 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x) (Nat.mul n_1 k) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec70422_1919_1_797 n)

omit [Fintype I] in
theorem ec70422_1919_1_817 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70422_1919_1_802 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70422_1919_1_802 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec70422_1919_1_802

omit [Fintype I] in
theorem ec70422_1919_1_818 :
    ∀ (n x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1919_1_797 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1919_1_797 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x)) (Nat.mul n_1 k) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec70422_1919_1_797 n)

omit [Fintype I] in
theorem ec70422_1919_1_819 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 714080256) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 714080256) ec70422_1919_1_144 (ec70422_1919_1_756 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 714080256) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 714080256) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 714080256) ec70422_1919_1_144 (ec70422_1919_1_756 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1919_1_144 d) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 714080256) ec70422_1919_1_144 (ec70422_1919_1_756 n)

omit [Fintype I] in
theorem ec70422_1919_1_820 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70422_1919_1_787 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70422_1919_1_787 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec70422_1919_1_787

omit [Fintype I] in
theorem ec70422_1919_1_822 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8788) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8788) ec70422_1919_1_140 (ec70422_1919_1_753 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8788) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8788) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8788) ec70422_1919_1_140 (ec70422_1919_1_753 n) d t :=
  fun (n : Real) ↦ ec70422_1919_1_259 (ec70422_1919_1_753 n)

omit [Fintype I] in
theorem ec70422_1919_1_823 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70422_1919_1_787 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70422_1919_1_787 y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec70422_1919_1_787 (Nat.add k l) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec70422_1919_1_787

omit [Fintype I] in
theorem ec70422_1919_1_824 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8788) ec70422_1919_1_140 (ec70422_1919_1_753 n) ec70422_1919_1_140 (ec70422_1919_1_753 n) :=
  fun (n : Real) ↦ ec70422_1919_1_222 (ec70422_1919_1_753 n)

omit [Fintype I] in
theorem ec70422_1919_1_825 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec70422_1919_1_787 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec70422_1919_1_787 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec70422_1919_1_787 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec70422_1919_1_787

omit [Fintype I] in
theorem ec70422_1919_1_826 :
    ∀ (n x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1919_1_779 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1919_1_779 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x)) (Nat.mul n_1 k) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec70422_1919_1_779 n)

omit [Fintype I] in
theorem ec70422_1919_1_828 :
    ∀ (n x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1919_1_797 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1919_1_797 n) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1919_1_797 n) (Nat.add k l) Bool.true :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec70422_1919_1_797 n)

omit [Fintype I] in
theorem ec70422_1919_1_829 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70422_1919_1_802 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70422_1919_1_802 y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec70422_1919_1_802 (Nat.add k l) Bool.false :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec70422_1919_1_802

omit [Fintype I] in
theorem ec70422_1919_1_830 :
    ∀ (n : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1919_1_797 n) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1919_1_797 n) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1919_1_797 n) (Nat.add k l) (Bool.or s t) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec70422_1919_1_797 n)

omit [Fintype I] in
theorem ec70422_1919_1_832 :
    ∀ (n x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1919_1_779 n) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1919_1_779 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x) (Nat.mul n_1 k) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec70422_1919_1_779 n)

omit [Fintype I] in
theorem ec70422_1919_1_833 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec70422_1919_1_802 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec70422_1919_1_802 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec70422_1919_1_802 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec70422_1919_1_802

omit [Fintype I] in
theorem ec70422_1919_1_834 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8788) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8788) ec70422_1919_1_140 (ec70422_1919_1_753 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8788) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8788) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8788) ec70422_1919_1_140 (ec70422_1919_1_753 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1919_1_140 d) :=
  fun (n : Real) ↦ ec70422_1919_1_238 (ec70422_1919_1_753 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_835 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (n : Real) ↦ ec70422_1919_1_220 (ec70422_1919_1_753 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_837 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (n : Real) ↦ ec70422_1919_1_218 (ec70422_1919_1_751 n)

omit [Fintype I] in
theorem ec70422_1919_1_838 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec70422_1919_1_802 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec70422_1919_1_802 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec70422_1919_1_802

omit [Fintype I] in
theorem ec70422_1919_1_839 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8788) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8788) ec70422_1919_1_140 (ec70422_1919_1_753 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8788) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8788) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8788) ec70422_1919_1_140 (ec70422_1919_1_753 n)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1919_1_140 d) :=
  fun (n : Real) ↦ ec70422_1919_1_232 (ec70422_1919_1_753 n)

omit [Fintype I] in
theorem ec70422_1919_1_840 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70422_1919_1_787 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70422_1919_1_787 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec70422_1919_1_787

omit [Fintype I] in
theorem ec70422_1919_1_841 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 714080256) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 714080256) ec70422_1919_1_144 (ec70422_1919_1_756 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 714080256) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 714080256) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 714080256) ec70422_1919_1_144 (ec70422_1919_1_756 n)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1919_1_144 d) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 714080256) ec70422_1919_1_144 (ec70422_1919_1_756 n)

omit [Fintype I] in
theorem ec70422_1919_1_842 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec70422_1919_1_154 ec70422_1919_1_760 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec70422_1919_1_154 ec70422_1919_1_760 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 5776) ec70422_1919_1_154 ec70422_1919_1_760

omit [Fintype I] in
theorem ec70422_1919_1_843 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec70422_1919_1_154 ec70422_1919_1_760 ec70422_1919_1_154 ec70422_1919_1_760 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 5776) ec70422_1919_1_154 ec70422_1919_1_760

omit [Fintype I] in
theorem ec70422_1919_1_844 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8788) ec70422_1919_1_140 ec70422_1919_1_759 ec70422_1919_1_140 ec70422_1919_1_759 :=
  ec70422_1919_1_222 ec70422_1919_1_759

omit [Fintype I] in
theorem ec70422_1919_1_845 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec70422_1919_1_150 ec70422_1919_1_761 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2724) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2724) ec70422_1919_1_150 ec70422_1919_1_761) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1919_1_150 d) :=
  ec70422_1919_1_242 ec70422_1919_1_761

omit [Fintype I] in
theorem ec70422_1919_1_847 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec70422_1919_1_162 ec70422_1919_1_762 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec70422_1919_1_162 ec70422_1919_1_762) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1919_1_162 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1076) ec70422_1919_1_162 ec70422_1919_1_762

omit [Fintype I] in
theorem ec70422_1919_1_849 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec70422_1919_1_162 ec70422_1919_1_762 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec70422_1919_1_162 ec70422_1919_1_762) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1919_1_162 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1076) ec70422_1919_1_162 ec70422_1919_1_762

omit [Fintype I] in
theorem ec70422_1919_1_851 :
    ∀ (n : Real) (k : Nat) (s : Bool) (n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1919_1_806 n) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1919_1_806 n) (Nat.mul (Nat.succ n_1) k) s :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec70422_1919_1_806 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_852 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec70422_1919_1_220 ec70422_1919_1_759

omit [Fintype I] in
theorem ec70422_1919_1_853 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8788) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8788) ec70422_1919_1_140 ec70422_1919_1_759 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8788) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8788) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8788) ec70422_1919_1_140 ec70422_1919_1_759 d t :=
  ec70422_1919_1_259 ec70422_1919_1_759

omit [Fintype I] in
theorem ec70422_1919_1_854 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec70422_1919_1_154 ec70422_1919_1_760 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5776) ec70422_1919_1_154 ec70422_1919_1_760) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1919_1_154 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 5776) ec70422_1919_1_154 ec70422_1919_1_760

omit [Fintype I] in
theorem ec70422_1919_1_855 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec70422_1919_1_159 ec70422_1919_1_763 ec70422_1919_1_159 ec70422_1919_1_763 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 503944) ec70422_1919_1_159 ec70422_1919_1_763

omit [Fintype I] in
theorem ec70422_1919_1_856 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec70422_1919_1_159 ec70422_1919_1_763 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec70422_1919_1_159 ec70422_1919_1_763) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1919_1_159 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 503944) ec70422_1919_1_159 ec70422_1919_1_763

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_857 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec70422_1919_1_218 ec70422_1919_1_761

omit [Fintype I] in
theorem ec70422_1919_1_858 :
    ∀ (n x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1919_1_806 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1919_1_806 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x)) (Nat.mul n_1 k) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec70422_1919_1_806 n)

omit [Fintype I] in
theorem ec70422_1919_1_859 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8788) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8788) ec70422_1919_1_140 ec70422_1919_1_759 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8788) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8788) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8788) ec70422_1919_1_140 ec70422_1919_1_759) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1919_1_140 d) :=
  ec70422_1919_1_232 ec70422_1919_1_759

omit [Fintype I] in
theorem ec70422_1919_1_860 :
    ∀ (n x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1919_1_835 n) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1919_1_835 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x) (Nat.mul n_1 k) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec70422_1919_1_835 n)

omit [Fintype I] in
theorem ec70422_1919_1_861 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec70422_1919_1_150 ec70422_1919_1_761 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2724) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec70422_1919_1_150 ec70422_1919_1_761 d t :=
  ec70422_1919_1_258 ec70422_1919_1_761

omit [Fintype I] in
theorem ec70422_1919_1_862 :
    ∀ (n : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1919_1_806 n) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1919_1_806 n) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1919_1_806 n) (Nat.add k l) (Bool.or s t) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec70422_1919_1_806 n)

omit [Fintype I] in
theorem ec70422_1919_1_863 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec70422_1919_1_159 ec70422_1919_1_763 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec70422_1919_1_159 ec70422_1919_1_763 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 503944) ec70422_1919_1_159 ec70422_1919_1_763

omit [Fintype I] in
theorem ec70422_1919_1_864 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec70422_1919_1_150 ec70422_1919_1_761 ec70422_1919_1_150 ec70422_1919_1_761 :=
  ec70422_1919_1_214 ec70422_1919_1_761

omit [Fintype I] in
theorem ec70422_1919_1_865 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec70422_1919_1_159 ec70422_1919_1_763 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec70422_1919_1_159 ec70422_1919_1_763) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1919_1_159 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 503944) ec70422_1919_1_159 ec70422_1919_1_763

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_866 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec70422_1919_1_162 ec70422_1919_1_762

omit [Fintype I] in
theorem ec70422_1919_1_867 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec70422_1919_1_150 ec70422_1919_1_761 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2724) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2724) ec70422_1919_1_150 ec70422_1919_1_761) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1919_1_150 d) :=
  ec70422_1919_1_217 ec70422_1919_1_761

omit [Fintype I] in
theorem ec70422_1919_1_869 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8788) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8788) ec70422_1919_1_140 ec70422_1919_1_759 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8788) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8788) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8788) ec70422_1919_1_140 ec70422_1919_1_759) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1919_1_140 d) :=
  ec70422_1919_1_238 ec70422_1919_1_759

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_871 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec70422_1919_1_159 ec70422_1919_1_763

omit [Fintype I] in
theorem ec70422_1919_1_872 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec70422_1919_1_154 ec70422_1919_1_760 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5776) ec70422_1919_1_154 ec70422_1919_1_760) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1919_1_154 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 5776) ec70422_1919_1_154 ec70422_1919_1_760

omit [Fintype I] in
theorem ec70422_1919_1_873 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec70422_1919_1_162 ec70422_1919_1_762 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec70422_1919_1_162 ec70422_1919_1_762 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1076) ec70422_1919_1_162 ec70422_1919_1_762

omit [Fintype I] in
theorem ec70422_1919_1_875 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec70422_1919_1_162 ec70422_1919_1_762 ec70422_1919_1_162 ec70422_1919_1_762 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1076) ec70422_1919_1_162 ec70422_1919_1_762

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_876 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5776) ec70422_1919_1_154 ec70422_1919_1_760

omit [Fintype I] in
theorem ec70422_1919_1_877 :
    ∀ (n x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1919_1_806 n) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1919_1_806 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x) (Nat.mul n_1 k) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec70422_1919_1_806 n)

omit [Fintype I] in
theorem ec70422_1919_1_878 :
    ∀ (n x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1919_1_835 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1919_1_835 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x)) (Nat.mul n_1 k) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec70422_1919_1_835 n)

omit [Fintype I] in
theorem ec70422_1919_1_881 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70422_1919_1_876 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70422_1919_1_876 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec70422_1919_1_876

omit [Fintype I] in
theorem ec70422_1919_1_882 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70422_1919_1_857 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70422_1919_1_857 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec70422_1919_1_857

omit [Fintype I] in
theorem ec70422_1919_1_883 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70422_1919_1_857 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70422_1919_1_857 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec70422_1919_1_857

omit [Fintype I] in
theorem ec70422_1919_1_885 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70422_1919_1_876 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70422_1919_1_876 y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec70422_1919_1_876 (Nat.add k l) Bool.false :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec70422_1919_1_876

omit [Fintype I] in
theorem ec70422_1919_1_886 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70422_1919_1_866 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70422_1919_1_866 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec70422_1919_1_866

omit [Fintype I] in
theorem ec70422_1919_1_888 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70422_1919_1_876 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70422_1919_1_876 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec70422_1919_1_876

omit [Fintype I] in
theorem ec70422_1919_1_889 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70422_1919_1_852 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70422_1919_1_852 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec70422_1919_1_852

omit [Fintype I] in
theorem ec70422_1919_1_890 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70422_1919_1_871 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70422_1919_1_871 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec70422_1919_1_871

omit [Fintype I] in
theorem ec70422_1919_1_891 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70422_1919_1_871 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70422_1919_1_871 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec70422_1919_1_871

omit [Fintype I] in
theorem ec70422_1919_1_892 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70422_1919_1_866 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70422_1919_1_866 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec70422_1919_1_866

omit [Fintype I] in
theorem ec70422_1919_1_893 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec70422_1919_1_871 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec70422_1919_1_871 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec70422_1919_1_871

omit [Fintype I] in
theorem ec70422_1919_1_894 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70422_1919_1_852 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70422_1919_1_852 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec70422_1919_1_852

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_901 :
    Nat :=
  Nat.add ec70422_1919_1_654 ec70422_1919_1_620

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_902 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 805306744) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 805306744) ec70422_1919_1_161) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 805306744) ec70422_1919_1_161 (ec70422_1919_1_486 n) (ec70422_1919_1_673 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_908 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 146031116308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 146031116308) ec70422_1919_1_98) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 146031116308) ec70422_1919_1_98 (ec70422_1919_1_506 n) (ec70422_1919_1_681 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_909 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4456492) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456492) ec70422_1919_1_88) :=
  fun (n : Real) ↦ ec70422_1919_1_147 (ec70422_1919_1_515 n) (ec70422_1919_1_680 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_911 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2359316) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2359316) ec70422_1919_1_113) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2359316) ec70422_1919_1_113 (ec70422_1919_1_484 n) (ec70422_1919_1_707 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_916 :
    Nat :=
  Nat.add ec70422_1919_1_540 ec70422_1919_1_727

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_917 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4456492) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456492) ec70422_1919_1_88) :=
  fun (n : Real) ↦ ec70422_1919_1_147 (ec70422_1919_1_531 n) (ec70422_1919_1_696 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_919 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 86512) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 86512) ec70422_1919_1_82) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 86512) ec70422_1919_1_82 (ec70422_1919_1_515 n) ec70422_1919_1_706

omit [Fintype I] in
theorem ec70422_1919_1_929 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 146031116308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 146031116308) ec70422_1919_1_160 (ec70422_1919_1_908 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 146031116308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 146031116308) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 146031116308) ec70422_1919_1_160 (ec70422_1919_1_908 n) d t :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 146031116308) ec70422_1919_1_160 (ec70422_1919_1_908 n)

omit [Fintype I] in
theorem ec70422_1919_1_930 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 146031116308) ec70422_1919_1_160 (ec70422_1919_1_908 n) ec70422_1919_1_160 (ec70422_1919_1_908 n) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 146031116308) ec70422_1919_1_160 (ec70422_1919_1_908 n)

omit [Fintype I] in
theorem ec70422_1919_1_931 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4456492) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4456492) ec70422_1919_1_155 (ec70422_1919_1_909 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456492) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456492) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4456492) ec70422_1919_1_155 (ec70422_1919_1_909 n)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1919_1_155 d) :=
  fun (n : Real) ↦ ec70422_1919_1_254 (ec70422_1919_1_909 n)

omit [Fintype I] in
theorem ec70422_1919_1_932 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4456492) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4456492) ec70422_1919_1_155 (ec70422_1919_1_909 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456492) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456492) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4456492) ec70422_1919_1_155 (ec70422_1919_1_909 n) d t :=
  fun (n : Real) ↦ ec70422_1919_1_212 (ec70422_1919_1_909 n)

omit [Fintype I] in
theorem ec70422_1919_1_934 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 146031116308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 146031116308) ec70422_1919_1_160 (ec70422_1919_1_908 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 146031116308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 146031116308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 146031116308) ec70422_1919_1_160 (ec70422_1919_1_908 n)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1919_1_160 d) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 146031116308) ec70422_1919_1_160 (ec70422_1919_1_908 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_935 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (n : Real) ↦ ec70422_1919_1_247 (ec70422_1919_1_909 n)

omit [Fintype I] in
theorem ec70422_1919_1_936 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4456492) ec70422_1919_1_155 (ec70422_1919_1_909 n) ec70422_1919_1_155 (ec70422_1919_1_909 n) :=
  fun (n : Real) ↦ ec70422_1919_1_267 (ec70422_1919_1_909 n)

omit [Fintype I] in
theorem ec70422_1919_1_937 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 146031116308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 146031116308) ec70422_1919_1_160 (ec70422_1919_1_908 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 146031116308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 146031116308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 146031116308) ec70422_1919_1_160 (ec70422_1919_1_908 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1919_1_160 d) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 146031116308) ec70422_1919_1_160 (ec70422_1919_1_908 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_938 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 146031116308) ec70422_1919_1_160 (ec70422_1919_1_908 n)

omit [Fintype I] in
theorem ec70422_1919_1_940 :
    ∀ (n x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1919_1_938 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1919_1_938 n) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1919_1_938 n) (Nat.add k l) Bool.true :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec70422_1919_1_938 n)

omit [Fintype I] in
theorem ec70422_1919_1_942 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2359316) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2359316) ec70422_1919_1_143 (ec70422_1919_1_911 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2359316) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2359316) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2359316) ec70422_1919_1_143 (ec70422_1919_1_911 n)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1919_1_143 d) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 2359316) ec70422_1919_1_143 (ec70422_1919_1_911 n)

omit [Fintype I] in
theorem ec70422_1919_1_944 :
    ∀ (n x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1919_1_938 n) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1919_1_938 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x) (Nat.mul n_1 k) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec70422_1919_1_938 n)

omit [Fintype I] in
theorem ec70422_1919_1_945 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2359316) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2359316) ec70422_1919_1_143 (ec70422_1919_1_911 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2359316) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2359316) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2359316) ec70422_1919_1_143 (ec70422_1919_1_911 n) d t :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 2359316) ec70422_1919_1_143 (ec70422_1919_1_911 n)

omit [Fintype I] in
theorem ec70422_1919_1_947 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2359316) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2359316) ec70422_1919_1_143 (ec70422_1919_1_911 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2359316) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2359316) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2359316) ec70422_1919_1_143 (ec70422_1919_1_911 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1919_1_143 d) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 2359316) ec70422_1919_1_143 (ec70422_1919_1_911 n)

omit [Fintype I] in
theorem ec70422_1919_1_948 :
    ∀ (n x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1919_1_938 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1919_1_938 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x)) (Nat.mul n_1 k) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec70422_1919_1_938 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_950 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2359316) ec70422_1919_1_143 (ec70422_1919_1_911 n)

omit [Fintype I] in
theorem ec70422_1919_1_952 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2359316) ec70422_1919_1_143 (ec70422_1919_1_911 n) ec70422_1919_1_143 (ec70422_1919_1_911 n) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 2359316) ec70422_1919_1_143 (ec70422_1919_1_911 n)

omit [Fintype I] in
theorem ec70422_1919_1_953 :
    ∀ (n x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1919_1_950 n) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1919_1_950 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x) (Nat.mul n_1 k) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec70422_1919_1_950 n)

omit [Fintype I] in
theorem ec70422_1919_1_954 :
    ∀ (n x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1919_1_950 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1919_1_950 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x)) (Nat.mul n_1 k) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec70422_1919_1_950 n)

omit [Fintype I] in
theorem ec70422_1919_1_955 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4456492) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4456492) ec70422_1919_1_155 (ec70422_1919_1_917 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456492) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456492) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4456492) ec70422_1919_1_155 (ec70422_1919_1_917 n) d t :=
  fun (n : Real) ↦ ec70422_1919_1_212 (ec70422_1919_1_917 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_956 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (n : Real) ↦ ec70422_1919_1_247 (ec70422_1919_1_917 n)

omit [Fintype I] in
theorem ec70422_1919_1_957 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4456492) ec70422_1919_1_155 (ec70422_1919_1_917 n) ec70422_1919_1_155 (ec70422_1919_1_917 n) :=
  fun (n : Real) ↦ ec70422_1919_1_267 (ec70422_1919_1_917 n)

omit [Fintype I] in
theorem ec70422_1919_1_958 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4456492) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4456492) ec70422_1919_1_155 (ec70422_1919_1_917 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456492) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456492) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4456492) ec70422_1919_1_155 (ec70422_1919_1_917 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1919_1_155 d) :=
  fun (n : Real) ↦ ec70422_1919_1_240 (ec70422_1919_1_917 n)

omit [Fintype I] in
theorem ec70422_1919_1_959 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4456492) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4456492) ec70422_1919_1_155 (ec70422_1919_1_917 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456492) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456492) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4456492) ec70422_1919_1_155 (ec70422_1919_1_917 n)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1919_1_155 d) :=
  fun (n : Real) ↦ ec70422_1919_1_254 (ec70422_1919_1_917 n)

omit [Fintype I] in
theorem ec70422_1919_1_963 :
    ∀ (n x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1919_1_956 n) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1919_1_956 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x) (Nat.mul n_1 k) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec70422_1919_1_956 n)

omit [Fintype I] in
theorem ec70422_1919_1_964 :
    ∀ (n x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1919_1_956 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1919_1_956 n) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1919_1_956 n) (Nat.add k l) Bool.true :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec70422_1919_1_956 n)

omit [Fintype I] in
theorem ec70422_1919_1_965 :
    ∀ (n x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1919_1_956 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1919_1_956 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x)) (Nat.mul n_1 k) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec70422_1919_1_956 n)

omit [Fintype I] in
theorem ec70422_1919_1_967 :
    ∀ (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70422_1919_1_787 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec70422_1919_1_125) ec70422_1919_1_423 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70422_1919_1_787 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec70422_1919_1_125)) (Nat.mul n ec70422_1919_1_423) :=
  ec70422_1919_1_820 ec70422_1919_1_125 ec70422_1919_1_423

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_970 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 86512) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 86512) ec70422_1919_1_156) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 86512) ec70422_1919_1_156 (ec70422_1919_1_55 n) (ec70422_1919_1_919 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_974 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3492) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3492) ec70422_1919_1_137) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3492) ec70422_1919_1_137 (ec70422_1919_1_515 n) ec70422_1919_1_774

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_975 :
    Nat :=
  Nat.add ec70422_1919_1_668 ec70422_1919_1_768

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_978 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36784) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36784) ec70422_1919_1_152) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36784) ec70422_1919_1_152 ec70422_1919_1_519 (ec70422_1919_1_783 n)

omit [Fintype I] in
theorem ec70422_1919_1_980 :
    ∀ (n : Real) (n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1919_1_938 n) ec70422_1919_1_125 ec70422_1919_1_260 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1919_1_938 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 ec70422_1919_1_125) (Nat.mul n_1 ec70422_1919_1_260) :=
  fun (n : Real) ↦ ec70422_1919_1_944 n ec70422_1919_1_125 ec70422_1919_1_260

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_982 :
    Nat :=
  Nat.add ec70422_1919_1_671 ec70422_1919_1_772

omit [Fintype I] in
theorem ec70422_1919_1_985 :
    ∀ (n : Real) (n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1919_1_956 n) ec70422_1919_1_125 ec70422_1919_1_243 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1919_1_956 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 ec70422_1919_1_125) (Nat.mul n_1 ec70422_1919_1_243) :=
  fun (n : Real) ↦ ec70422_1919_1_963 n ec70422_1919_1_125 ec70422_1919_1_243

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_989 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3492) ec70422_1919_1_246 (ec70422_1919_1_974 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_1003 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36784) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36784) ec70422_1919_1_213) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36784) ec70422_1919_1_213 ec70422_1919_1_67 (ec70422_1919_1_978 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_1007 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 86512) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 86512) ec70422_1919_1_245) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 86512) ec70422_1919_1_245 ec70422_1919_1_520 (ec70422_1919_1_970 n)

omit [Fintype I] in
theorem ec70422_1919_1_1015 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec70422_1919_1_93 ec70422_1919_1_687 ec70422_1919_1_54 ec70422_1919_1_326 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 44) ec70422_1919_1_93 ec70422_1919_1_687 ec70422_1919_1_54 ec70422_1919_1_502 ec70422_1919_1_326 ec70422_1919_1_734

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_1016 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36784) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36784) ec70422_1919_1_285) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36784) ec70422_1919_1_285 ec70422_1919_1_72 (ec70422_1919_1_1003 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_1020 :
    Real → (I : Type) → Fintype.{0} I → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 86512) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 86512) ec70422_1919_1_286) :=
  fun (n : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 86512) ec70422_1919_1_286 (ec70422_1919_1_168 I ec_h0) (ec70422_1919_1_1007 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_1023 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 805306744) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 805306744) ec70422_1919_1_265) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 805306744) ec70422_1919_1_265 (ec70422_1919_1_951 n) (ec70422_1919_1_902 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_1025 :
    Real → (I : Type) → Fintype.{0} I → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 86512) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 86512) ec70422_1919_1_381) :=
  fun (n : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 86512) ec70422_1919_1_381 ec70422_1919_1_67 (ec70422_1919_1_1020 n I ec_h0)

omit [Fintype I] in
theorem ec70422_1919_1_1026 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 27090000) ec70422_1919_1_256 ec70422_1919_1_740 ec70422_1919_1_151 ec70422_1919_1_661 :=
  ec70422_1919_1_798 ec70422_1919_1_151 ec70422_1919_1_66 ec70422_1919_1_661 ec70422_1919_1_804

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_1027 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36784) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36784) ec70422_1919_1_395) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36784) ec70422_1919_1_395 (ec70422_1919_1_515 n) (ec70422_1919_1_1016 n)

omit [Fintype I] in
theorem ec70422_1919_1_1028 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3236) ec70422_1919_1_233 ec70422_1919_1_741 ec70422_1919_1_136 ec70422_1919_1_657 :=
  ec70422_1919_1_788 ec70422_1919_1_136 ec70422_1919_1_65 ec70422_1919_1_657 ec70422_1919_1_801

omit [Fintype I] in
theorem ec70422_1919_1_1029 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3276820) ec70422_1919_1_133 (ec70422_1919_1_744 n) ec70422_1919_1_87 (ec70422_1919_1_701 n) :=
  fun (n : Real) ↦ ec70422_1919_1_777 n ec70422_1919_1_87 (ec70422_1919_1_55 n) (ec70422_1919_1_701 n) (ec70422_1919_1_792 n)

omit [Fintype I] in
theorem ec70422_1919_1_1030 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 930736592912384) ec70422_1919_1_134 (ec70422_1919_1_747 n) ec70422_1919_1_80 (ec70422_1919_1_699 n) :=
  fun (n : Real) ↦ ec70422_1919_1_793 n ec70422_1919_1_80 (ec70422_1919_1_5 n) (ec70422_1919_1_699 n) (ec70422_1919_1_791 n)

omit [Fintype I] in
theorem ec70422_1919_1_1032 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8788) ec70422_1919_1_140 (ec70422_1919_1_753 n) ec70422_1919_1_110 (ec70422_1919_1_503 n) :=
  fun (n : Real) ↦ ec70422_1919_1_822 n ec70422_1919_1_110 ec70422_1919_1_534 (ec70422_1919_1_503 n) (ec70422_1919_1_824 n)

omit [Fintype I] in
theorem ec70422_1919_1_1034 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 714080256) ec70422_1919_1_144 (ec70422_1919_1_756 n) ec70422_1919_1_91 (ec70422_1919_1_498 n) :=
  fun (n : Real) ↦ ec70422_1919_1_805 n ec70422_1919_1_91 ec70422_1919_1_520 (ec70422_1919_1_498 n) (ec70422_1919_1_807 n)

omit [Fintype I] in
theorem ec70422_1919_1_1035 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec70422_1919_1_159 ec70422_1919_1_763 ec70422_1919_1_92 ec70422_1919_1_509 :=
  ec70422_1919_1_863 ec70422_1919_1_92 ec70422_1919_1_530 ec70422_1919_1_509 ec70422_1919_1_855

omit [Fintype I] in
theorem ec70422_1919_1_1036 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec70422_1919_1_162 ec70422_1919_1_762 ec70422_1919_1_102 ec70422_1919_1_710 :=
  ec70422_1919_1_873 ec70422_1919_1_102 ec70422_1919_1_66 ec70422_1919_1_710 ec70422_1919_1_875

omit [Fintype I] in
theorem ec70422_1919_1_1037 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec70422_1919_1_154 ec70422_1919_1_760 ec70422_1919_1_78 ec70422_1919_1_715 :=
  ec70422_1919_1_842 ec70422_1919_1_78 ec70422_1919_1_65 ec70422_1919_1_715 ec70422_1919_1_843

omit [Fintype I] in
theorem ec70422_1919_1_1038 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec70422_1919_1_150 ec70422_1919_1_761 ec70422_1919_1_104 ec70422_1919_1_717 :=
  ec70422_1919_1_861 ec70422_1919_1_104 ec70422_1919_1_67 ec70422_1919_1_717 ec70422_1919_1_864

omit [Fintype I] in
theorem ec70422_1919_1_1039 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8788) ec70422_1919_1_140 ec70422_1919_1_759 ec70422_1919_1_110 ec70422_1919_1_708 :=
  ec70422_1919_1_853 ec70422_1919_1_110 ec70422_1919_1_68 ec70422_1919_1_708 ec70422_1919_1_844

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_1042 :
    Real → (I : Type) → Fintype.{0} I → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 86512) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 86512) ec70422_1919_1_451) :=
  fun (n : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 86512) ec70422_1919_1_451 ec70422_1919_1_72 (ec70422_1919_1_1025 n I ec_h0)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_1044 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36784) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36784) ec70422_1919_1_444) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36784) ec70422_1919_1_444 ec70422_1919_1_65 (ec70422_1919_1_1027 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_1050 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 805306744) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 805306744) ec70422_1919_1_337) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 805306744) ec70422_1919_1_337 (ec70422_1919_1_698 n) (ec70422_1919_1_1023 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_1052 :
    Real → (I : Type) → Fintype.{0} I → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 86512) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 86512) ec70422_1919_1_483) :=
  fun (n : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 86512) ec70422_1919_1_483 ec70422_1919_1_65 (ec70422_1919_1_1042 n I ec_h0)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_1053 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36784) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36784) ec70422_1919_1_482) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36784) ec70422_1919_1_482 (ec70422_1919_1_55 n) (ec70422_1919_1_1044 n)

omit [Fintype I] in
theorem ec70422_1919_1_1056 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 146031116308) ec70422_1919_1_160 (ec70422_1919_1_908 n) ec70422_1919_1_98 (ec70422_1919_1_681 n) :=
  fun (n : Real) ↦ ec70422_1919_1_929 n ec70422_1919_1_98 (ec70422_1919_1_506 n) (ec70422_1919_1_681 n) (ec70422_1919_1_930 n)

omit [Fintype I] in
theorem ec70422_1919_1_1057 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4456492) ec70422_1919_1_155 (ec70422_1919_1_909 n) ec70422_1919_1_88 (ec70422_1919_1_680 n) :=
  fun (n : Real) ↦ ec70422_1919_1_932 n ec70422_1919_1_88 (ec70422_1919_1_515 n) (ec70422_1919_1_680 n) (ec70422_1919_1_936 n)

omit [Fintype I] in
theorem ec70422_1919_1_1059 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2359316) ec70422_1919_1_143 (ec70422_1919_1_911 n) ec70422_1919_1_113 (ec70422_1919_1_707 n) :=
  fun (n : Real) ↦ ec70422_1919_1_945 n ec70422_1919_1_113 (ec70422_1919_1_484 n) (ec70422_1919_1_707 n) (ec70422_1919_1_952 n)

omit [Fintype I] in
theorem ec70422_1919_1_1060 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4456492) ec70422_1919_1_155 (ec70422_1919_1_917 n) ec70422_1919_1_88 (ec70422_1919_1_696 n) :=
  fun (n : Real) ↦ ec70422_1919_1_955 n ec70422_1919_1_88 (ec70422_1919_1_531 n) (ec70422_1919_1_696 n) (ec70422_1919_1_957 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_1065 :
    Real → (I : Type) → Fintype.{0} I → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (n : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 86512) ec70422_1919_1_491 (ec70422_1919_1_1052 n I ec_h0)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_1075 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36784) ec70422_1919_1_497 (ec70422_1919_1_1053 n)

omit [Fintype I] in
theorem ec70422_1919_1_1085 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8788) ec70422_1919_1_140 (ec70422_1919_1_753 n) ec70422_1919_1_25 ec70422_1919_1_322 :=
  fun (n : Real) ↦ ec70422_1919_1_822 n ec70422_1919_1_25 (ec70422_1919_1_5 n) ec70422_1919_1_322 (ec70422_1919_1_1032 n)

omit [Fintype I] in
theorem ec70422_1919_1_1086 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 714080256) ec70422_1919_1_144 (ec70422_1919_1_756 n) ec70422_1919_1_8 ec70422_1919_1_346 :=
  fun (n : Real) ↦ ec70422_1919_1_805 n ec70422_1919_1_8 (ec70422_1919_1_55 n) ec70422_1919_1_346 (ec70422_1919_1_1034 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_1087 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 805306744) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 805306744) ec70422_1919_1_392) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 805306744) ec70422_1919_1_392 (ec70422_1919_1_641 n) (ec70422_1919_1_1050 n)

omit [Fintype I] in
theorem ec70422_1919_1_1089 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec70422_1919_1_159 ec70422_1919_1_763 ec70422_1919_1_21 ec70422_1919_1_253 :=
  ec70422_1919_1_863 ec70422_1919_1_21 ec70422_1919_1_125 ec70422_1919_1_253 ec70422_1919_1_1035

omit [Fintype I] in
theorem ec70422_1919_1_1090 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 27090000) ec70422_1919_1_256 ec70422_1919_1_740 ec70422_1919_1_115 ec70422_1919_1_511 :=
  ec70422_1919_1_798 ec70422_1919_1_115 ec70422_1919_1_68 ec70422_1919_1_511 ec70422_1919_1_1026

omit [Fintype I] in
theorem ec70422_1919_1_1091 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3236) ec70422_1919_1_233 ec70422_1919_1_741 ec70422_1919_1_97 ec70422_1919_1_516 :=
  ec70422_1919_1_788 ec70422_1919_1_97 ec70422_1919_1_72 ec70422_1919_1_516 ec70422_1919_1_1028

omit [Fintype I] in
theorem ec70422_1919_1_1093 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 930736592912384) ec70422_1919_1_134 (ec70422_1919_1_747 n) ec70422_1919_1_63 ec70422_1919_1_354 :=
  fun (n : Real) ↦ ec70422_1919_1_793 n ec70422_1919_1_63 (ec70422_1919_1_506 n) ec70422_1919_1_354 (ec70422_1919_1_1030 n)

omit [Fintype I] in
theorem ec70422_1919_1_1095 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3276820) ec70422_1919_1_133 (ec70422_1919_1_744 n) ec70422_1919_1_61 ec70422_1919_1_317 :=
  fun (n : Real) ↦ ec70422_1919_1_777 n ec70422_1919_1_61 (ec70422_1919_1_515 n) ec70422_1919_1_317 (ec70422_1919_1_1029 n)

omit [Fintype I] in
theorem ec70422_1919_1_1098 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec70422_1919_1_154 ec70422_1919_1_760 ec70422_1919_1_45 ec70422_1919_1_342 :=
  ec70422_1919_1_842 ec70422_1919_1_45 ec70422_1919_1_519 ec70422_1919_1_342 ec70422_1919_1_1037

omit [Fintype I] in
theorem ec70422_1919_1_1099 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec70422_1919_1_162 ec70422_1919_1_762 ec70422_1919_1_40 ec70422_1919_1_307 :=
  ec70422_1919_1_873 ec70422_1919_1_40 ec70422_1919_1_530 ec70422_1919_1_307 ec70422_1919_1_1036

omit [Fintype I] in
theorem ec70422_1919_1_1100 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8788) ec70422_1919_1_140 ec70422_1919_1_759 ec70422_1919_1_25 ec70422_1919_1_322 :=
  ec70422_1919_1_853 ec70422_1919_1_25 ec70422_1919_1_534 ec70422_1919_1_322 ec70422_1919_1_1039

omit [Fintype I] in
theorem ec70422_1919_1_1101 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec70422_1919_1_150 ec70422_1919_1_761 ec70422_1919_1_16 ec70422_1919_1_332 :=
  ec70422_1919_1_861 ec70422_1919_1_16 ec70422_1919_1_520 ec70422_1919_1_332 ec70422_1919_1_1038

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_1104 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 805306744) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 805306744) ec70422_1919_1_449) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 805306744) ec70422_1919_1_449 (ec70422_1919_1_434 n) (ec70422_1919_1_1087 n)

omit [Fintype I] in
theorem ec70422_1919_1_1105 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 714080256) ec70422_1919_1_144 (ec70422_1919_1_756 n)) ec70422_1919_1_125 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1919_1_144 (nat_lit 1)) :=
  fun (n : Real) ↦ ec70422_1919_1_841 n (nat_lit 1) ec70422_1919_1_125 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 714080256)) (ec70422_1919_1_1086 n)

omit [Fintype I] in
theorem ec70422_1919_1_1106 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4456492) ec70422_1919_1_155 (ec70422_1919_1_909 n) ec70422_1919_1_58 ec70422_1919_1_295 :=
  fun (n : Real) ↦ ec70422_1919_1_932 n ec70422_1919_1_58 (ec70422_1919_1_486 n) ec70422_1919_1_295 (ec70422_1919_1_1057 n)

omit [Fintype I] in
theorem ec70422_1919_1_1107 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 146031116308) ec70422_1919_1_160 (ec70422_1919_1_908 n) ec70422_1919_1_18 ec70422_1919_1_292 :=
  fun (n : Real) ↦ ec70422_1919_1_929 n ec70422_1919_1_18 (ec70422_1919_1_484 n) ec70422_1919_1_292 (ec70422_1919_1_1056 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_1108 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 805306744) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 805306744) ec70422_1919_1_480) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 805306744) ec70422_1919_1_480 (ec70422_1919_1_537 n) (ec70422_1919_1_1104 n)

omit [Fintype I] in
theorem ec70422_1919_1_1109 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 930736592912384) ec70422_1919_1_134 (ec70422_1919_1_747 n)) ec70422_1919_1_125 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1919_1_134 (nat_lit 1)) :=
  fun (n : Real) ↦ ec70422_1919_1_780 n (nat_lit 1) ec70422_1919_1_125 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 930736592912384)) (ec70422_1919_1_1093 n)

omit [Fintype I] in
theorem ec70422_1919_1_1110 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2359316) ec70422_1919_1_143 (ec70422_1919_1_911 n) ec70422_1919_1_37 ec70422_1919_1_310 :=
  fun (n : Real) ↦ ec70422_1919_1_945 n ec70422_1919_1_37 (ec70422_1919_1_531 n) ec70422_1919_1_310 (ec70422_1919_1_1059 n)

omit [Fintype I] in
theorem ec70422_1919_1_1111 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 27090000) ec70422_1919_1_256 ec70422_1919_1_740) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec70422_1919_1_125) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1919_1_256 ec70422_1919_1_46) :=
  ec70422_1919_1_800 ec70422_1919_1_46 ec70422_1919_1_125 ec70422_1919_1_231 ec70422_1919_1_1090

omit [Fintype I] in
theorem ec70422_1919_1_1112 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 27090000) ec70422_1919_1_256 ec70422_1919_1_740 ec70422_1919_1_46 ec70422_1919_1_231 :=
  ec70422_1919_1_798 ec70422_1919_1_46 ec70422_1919_1_125 ec70422_1919_1_231 ec70422_1919_1_1090

omit [Fintype I] in
theorem ec70422_1919_1_1113 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3236) ec70422_1919_1_233 ec70422_1919_1_741 ec70422_1919_1_38 ec70422_1919_1_362 :=
  ec70422_1919_1_788 ec70422_1919_1_38 ec70422_1919_1_67 ec70422_1919_1_362 ec70422_1919_1_1091

omit [Fintype I] in
theorem ec70422_1919_1_1114 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4456492) ec70422_1919_1_155 (ec70422_1919_1_917 n) ec70422_1919_1_58 ec70422_1919_1_295 :=
  fun (n : Real) ↦ ec70422_1919_1_955 n ec70422_1919_1_58 (ec70422_1919_1_494 n) ec70422_1919_1_295 (ec70422_1919_1_1060 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_1117 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 805306744) ec70422_1919_1_493 (ec70422_1919_1_1108 n)

omit [Fintype I] in
theorem ec70422_1919_1_1128 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3236) ec70422_1919_1_233 ec70422_1919_1_741) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec70422_1919_1_125) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1919_1_233 (nat_lit 1)) :=
  ec70422_1919_1_782 (nat_lit 1) ec70422_1919_1_125 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3236)) ec70422_1919_1_1113

omit [Fintype I] in
theorem ec70422_1919_1_1129 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4456492) ec70422_1919_1_155 (ec70422_1919_1_909 n)) ec70422_1919_1_125 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1919_1_155 (nat_lit 1)) :=
  fun (n : Real) ↦ ec70422_1919_1_931 n (nat_lit 1) ec70422_1919_1_125 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4456492)) (ec70422_1919_1_1106 n)

omit [Fintype I] in
theorem ec70422_1919_1_1130 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 146031116308) ec70422_1919_1_160 (ec70422_1919_1_908 n)) ec70422_1919_1_125 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1919_1_160 (nat_lit 1)) :=
  fun (n : Real) ↦ ec70422_1919_1_934 n (nat_lit 1) ec70422_1919_1_125 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 146031116308)) (ec70422_1919_1_1107 n)

omit [Fintype I] in
theorem ec70422_1919_1_1131 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4456492) ec70422_1919_1_155 (ec70422_1919_1_917 n)) ec70422_1919_1_125 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1919_1_155 (nat_lit 1)) :=
  fun (n : Real) ↦ ec70422_1919_1_959 n (nat_lit 1) ec70422_1919_1_125 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4456492)) (ec70422_1919_1_1114 n)

omit [Fintype I] in
theorem ec70422_1919_1_1146 :
    @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70422_1919_1_502 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 44) ec70422_1919_1_93 ec70422_1919_1_687 (Nat.add ec70422_1919_1_372 ec70422_1919_1_500) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70422_1919_1_502 (nat_lit 0) (ec70422_1919_1_129 ec70422_1919_1_54) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec70422_1919_1_733) (ec70422_1919_1_735 ec70422_1919_1_54 ec70422_1919_1_502 ec70422_1919_1_326 ec70422_1919_1_734) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec70422_1919_1_733 ec70422_1919_1_372 ec70422_1919_1_500 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec70422_1919_1_733 ec70422_1919_1_215 Bool.true (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec70422_1919_1_733 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70422_1919_1_125 (nat_lit 0) ec70422_1919_1_158 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec70422_1919_1_733) (ec70422_1919_1_732 (nat_lit 1) ec70422_1919_1_125 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44)) ec70422_1919_1_1015) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec70422_1919_1_733 ec70422_1919_1_201 ec70422_1919_1_502 ec70422_1919_1_269 ec70422_1919_1_241 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec70422_1919_1_733 ec70422_1919_1_125 ec70422_1919_1_146 (nat_lit 10) (ec70422_1919_1_735 (nat_lit 1) ec70422_1919_1_125 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44)) ec70422_1919_1_1015)) (ec70422_1919_1_732 ec70422_1919_1_54 ec70422_1919_1_502 ec70422_1919_1_326 ec70422_1919_1_734) ec70422_1919_1_655))

omit [Fintype I] in
theorem ec70422_1919_1_1148 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec70422_1919_1_502) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true n) :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true ec70422_1919_1_502 n hn ec70422_1919_1_1146

omit [Fintype I] in
theorem ec70422_1919_1_1177 :
    @LE.le.{0} Real Real.instLE ec70422_1919_1_202 ec70422_1919_1_543 :=
  ec70422_1919_1_235 ec70422_1919_1_761 (Nat.add ec70422_1919_1_600 ec70422_1919_1_625) ec70422_1919_1_202 ec70422_1919_1_543 ec70422_1919_1_300 (Nat.mul (nat_lit 128) ec70422_1919_1_336) (ec70422_1919_1_882 ec70422_1919_1_125 ec70422_1919_1_219 (nat_lit 425) (ec70422_1919_1_867 (nat_lit 1) ec70422_1919_1_125 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2724)) ec70422_1919_1_1101)) (ec70422_1919_1_883 ec70422_1919_1_520 ec70422_1919_1_336 (nat_lit 128) (ec70422_1919_1_845 ec70422_1919_1_16 ec70422_1919_1_520 ec70422_1919_1_332 ec70422_1919_1_1038)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec70422_1919_1_857 ec70422_1919_1_600 ec70422_1919_1_625 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec70422_1919_1_857 ec70422_1919_1_202 ec70422_1919_1_122 ec70422_1919_1_347 ec70422_1919_1_457 (ec70422_1919_1_883 ec70422_1919_1_125 ec70422_1919_1_252 (nat_lit 425) (ec70422_1919_1_845 (nat_lit 1) ec70422_1919_1_125 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2724)) ec70422_1919_1_1101)) (ec70422_1919_1_882 ec70422_1919_1_67 ec70422_1919_1_419 (nat_lit 128) (ec70422_1919_1_867 ec70422_1919_1_104 ec70422_1919_1_67 ec70422_1919_1_717 ec70422_1919_1_864)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 3236) ec70422_1919_1_233 ec70422_1919_1_741 (Nat.add ec70422_1919_1_650 ec70422_1919_1_982) ec70422_1919_1_202 ec70422_1919_1_122 (Nat.mul (nat_lit 425) ec70422_1919_1_352) (Nat.mul (nat_lit 128) ec70422_1919_1_422) (ec70422_1919_1_811 ec70422_1919_1_125 ec70422_1919_1_352 (nat_lit 425) (ec70422_1919_1_786 (nat_lit 1) ec70422_1919_1_125 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3236)) ec70422_1919_1_1113)) (ec70422_1919_1_817 ec70422_1919_1_67 ec70422_1919_1_422 (nat_lit 128) (ec70422_1919_1_782 ec70422_1919_1_38 ec70422_1919_1_67 ec70422_1919_1_362 ec70422_1919_1_1091)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (ec70422_1919_1_833 ec70422_1919_1_650 ec70422_1919_1_982 Bool.false Bool.false (ec70422_1919_1_838 ec70422_1919_1_606 Bool.false (nat_lit 127) (ec70422_1919_1_829 ec70422_1919_1_125 ec70422_1919_1_72 ec70422_1919_1_359 ec70422_1919_1_439 ec70422_1919_1_1128 (ec70422_1919_1_786 ec70422_1919_1_97 ec70422_1919_1_72 ec70422_1919_1_516 ec70422_1919_1_1028) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW ec70422_1919_1_125 ec70422_1919_1_519 ec70422_1919_1_72 ec70422_1919_1_907 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec70422_1919_1_72 ec70422_1919_1_519 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true))))) (ec70422_1919_1_833 ec70422_1919_1_671 ec70422_1919_1_772 Bool.false Bool.false (ec70422_1919_1_829 ec70422_1919_1_181 ec70422_1919_1_126 ec70422_1919_1_421 ec70422_1919_1_499 (ec70422_1919_1_817 ec70422_1919_1_125 ec70422_1919_1_359 (nat_lit 297) ec70422_1919_1_1128) (ec70422_1919_1_811 ec70422_1919_1_65 ec70422_1919_1_478 (nat_lit 128) (ec70422_1919_1_786 ec70422_1919_1_136 ec70422_1919_1_65 ec70422_1919_1_657 ec70422_1919_1_801)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 5776) ec70422_1919_1_154 ec70422_1919_1_760 (Nat.add ec70422_1919_1_563 ec70422_1919_1_642) ec70422_1919_1_181 ec70422_1919_1_126 (Nat.mul (nat_lit 297) ec70422_1919_1_223) (Nat.mul (nat_lit 128) ec70422_1919_1_400) (ec70422_1919_1_888 ec70422_1919_1_125 ec70422_1919_1_223 (nat_lit 297) (ec70422_1919_1_872 (nat_lit 1) ec70422_1919_1_125 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5776)) ec70422_1919_1_1098)) (ec70422_1919_1_881 ec70422_1919_1_65 ec70422_1919_1_400 (nat_lit 128) (ec70422_1919_1_854 ec70422_1919_1_78 ec70422_1919_1_65 ec70422_1919_1_715 ec70422_1919_1_843)) (nat_lit 1) (@Eq.refl.{1} Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec70422_1919_1_876 ec70422_1919_1_563 ec70422_1919_1_642 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec70422_1919_1_876 ec70422_1919_1_528 Bool.false (nat_lit 593) (ec70422_1919_1_885 ec70422_1919_1_125 ec70422_1919_1_519 ec70422_1919_1_266 ec70422_1919_1_328 (ec70422_1919_1_854 (nat_lit 1) ec70422_1919_1_125 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5776)) ec70422_1919_1_1098) (ec70422_1919_1_872 ec70422_1919_1_45 ec70422_1919_1_519 ec70422_1919_1_342 ec70422_1919_1_1037) ec70422_1919_1_907)) (ec70422_1919_1_885 ec70422_1919_1_547 ec70422_1919_1_128 ec70422_1919_1_426 ec70422_1919_1_461 (ec70422_1919_1_881 ec70422_1919_1_519 ec70422_1919_1_291 (nat_lit 594) (ec70422_1919_1_854 ec70422_1919_1_45 ec70422_1919_1_519 ec70422_1919_1_342 ec70422_1919_1_1037)) (ec70422_1919_1_888 ec70422_1919_1_65 ec70422_1919_1_406 (nat_lit 256) (ec70422_1919_1_872 ec70422_1919_1_78 ec70422_1919_1_65 ec70422_1919_1_715 ec70422_1919_1_843)) ec70422_1919_1_377)))) (ec70422_1919_1_838 ec70422_1919_1_764 Bool.false (nat_lit 127) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec70422_1919_1_802 ec70422_1919_1_353 ec70422_1919_1_67 ec70422_1919_1_691 ec70422_1919_1_425 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM ec70422_1919_1_802 ec70422_1919_1_130 ec70422_1919_1_65 ec70422_1919_1_476 ec70422_1919_1_475 (ec70422_1919_1_817 ec70422_1919_1_72 ec70422_1919_1_459 (nat_lit 1) (ec70422_1919_1_782 ec70422_1919_1_97 ec70422_1919_1_72 ec70422_1919_1_516 ec70422_1919_1_1028)) (ec70422_1919_1_782 ec70422_1919_1_136 ec70422_1919_1_65 ec70422_1919_1_657 ec70422_1919_1_801)) (ec70422_1919_1_786 ec70422_1919_1_38 ec70422_1919_1_67 ec70422_1919_1_362 ec70422_1919_1_1091) ec70422_1919_1_375)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec70422_1919_1_857 ec70422_1919_1_566 Bool.false (nat_lit 127) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec70422_1919_1_857 ec70422_1919_1_67 ec70422_1919_1_520 ec70422_1919_1_428 ec70422_1919_1_335 (ec70422_1919_1_845 ec70422_1919_1_104 ec70422_1919_1_67 ec70422_1919_1_717 ec70422_1919_1_864) (ec70422_1919_1_867 ec70422_1919_1_16 ec70422_1919_1_520 ec70422_1919_1_332 ec70422_1919_1_1038) ec70422_1919_1_593)))

omit [Fintype I] in
theorem ec70422_1919_1_1178 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec70422_1919_1_852 ec70422_1919_1_619 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec70422_1919_1_852 (Nat.add ec70422_1919_1_613 ec70422_1919_1_619) (Bool.or Bool.true Bool.false) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec70422_1919_1_852 ec70422_1919_1_613 ec70422_1919_1_619 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec70422_1919_1_852 ec70422_1919_1_204 ec70422_1919_1_121 ec70422_1919_1_304 ec70422_1919_1_463 (ec70422_1919_1_894 ec70422_1919_1_125 ec70422_1919_1_226 (nat_lit 1173) (ec70422_1919_1_869 (nat_lit 1) ec70422_1919_1_125 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8788)) ec70422_1919_1_1100)) (ec70422_1919_1_889 ec70422_1919_1_68 ec70422_1919_1_418 (nat_lit 512) (ec70422_1919_1_859 ec70422_1919_1_110 ec70422_1919_1_68 ec70422_1919_1_708 ec70422_1919_1_844)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 27090000) ec70422_1919_1_256 ec70422_1919_1_740 (Nat.add ec70422_1919_1_720 ec70422_1919_1_975) ec70422_1919_1_204 ec70422_1919_1_121 (Nat.mul (nat_lit 1173) ec70422_1919_1_379) (Nat.mul (nat_lit 512) ec70422_1919_1_445) (ec70422_1919_1_840 ec70422_1919_1_125 ec70422_1919_1_379 (nat_lit 1173) (ec70422_1919_1_789 ec70422_1919_1_46 ec70422_1919_1_125 ec70422_1919_1_231 ec70422_1919_1_1090)) (ec70422_1919_1_820 ec70422_1919_1_68 ec70422_1919_1_445 (nat_lit 512) (ec70422_1919_1_800 ec70422_1919_1_115 ec70422_1919_1_68 ec70422_1919_1_511 ec70422_1919_1_1026)) (nat_lit 2499) (@Eq.refl.{1} Bool Bool.true) (ec70422_1919_1_825 ec70422_1919_1_720 ec70422_1919_1_975 Bool.true Bool.true (ec70422_1919_1_815 ec70422_1919_1_695 Bool.true (nat_lit 12799) (ec70422_1919_1_823 ec70422_1919_1_200 ec70422_1919_1_118 ec70422_1919_1_458 ec70422_1919_1_490 (ec70422_1919_1_967 (nat_lit 69) ec70422_1919_1_1111) (ec70422_1919_1_840 ec70422_1919_1_66 ec70422_1919_1_481 (nat_lit 100) (ec70422_1919_1_789 ec70422_1919_1_151 ec70422_1919_1_66 ec70422_1919_1_661 ec70422_1919_1_804)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 1076) ec70422_1919_1_162 ec70422_1919_1_762 (Nat.add ec70422_1919_1_589 ec70422_1919_1_624) ec70422_1919_1_200 ec70422_1919_1_118 (Nat.mul (nat_lit 69) ec70422_1919_1_251) (Nat.mul (nat_lit 100) ec70422_1919_1_401) (ec70422_1919_1_886 ec70422_1919_1_125 ec70422_1919_1_251 (nat_lit 69) (ec70422_1919_1_849 (nat_lit 1) ec70422_1919_1_125 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec70422_1919_1_1099)) (ec70422_1919_1_892 ec70422_1919_1_66 ec70422_1919_1_401 (nat_lit 100) (ec70422_1919_1_847 ec70422_1919_1_102 ec70422_1919_1_66 ec70422_1919_1_710 ec70422_1919_1_875)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec70422_1919_1_866 ec70422_1919_1_589 ec70422_1919_1_624 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec70422_1919_1_866 ec70422_1919_1_200 ec70422_1919_1_545 ec70422_1919_1_294 ec70422_1919_1_393 (ec70422_1919_1_892 ec70422_1919_1_125 ec70422_1919_1_261 (nat_lit 69) (ec70422_1919_1_847 (nat_lit 1) ec70422_1919_1_125 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec70422_1919_1_1099)) (ec70422_1919_1_886 ec70422_1919_1_530 ec70422_1919_1_303 (nat_lit 100) (ec70422_1919_1_849 ec70422_1919_1_40 ec70422_1919_1_530 ec70422_1919_1_307 ec70422_1919_1_1036)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec70422_1919_1_866 ec70422_1919_1_570 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec70422_1919_1_866 ec70422_1919_1_530 ec70422_1919_1_66 ec70422_1919_1_312 ec70422_1919_1_416 (ec70422_1919_1_847 ec70422_1919_1_40 ec70422_1919_1_530 ec70422_1919_1_307 ec70422_1919_1_1036) (ec70422_1919_1_849 ec70422_1919_1_102 ec70422_1919_1_66 ec70422_1919_1_710 ec70422_1919_1_875) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false))))))) (ec70422_1919_1_825 ec70422_1919_1_668 ec70422_1919_1_768 Bool.true Bool.false (ec70422_1919_1_815 ec70422_1919_1_631 Bool.true (nat_lit 99) (ec70422_1919_1_823 ec70422_1919_1_167 ec70422_1919_1_119 ec70422_1919_1_468 ec70422_1919_1_405 (ec70422_1919_1_967 (nat_lit 20493) ec70422_1919_1_1111) (ec70422_1919_1_840 ec70422_1919_1_76 ec70422_1919_1_343 (nat_lit 12800) (ec70422_1919_1_789 (nat_lit 1) ec70422_1919_1_76 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 27090000)) ec70422_1919_1_1112)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 503944) ec70422_1919_1_159 ec70422_1919_1_763 (Nat.add ec70422_1919_1_666 ec70422_1919_1_647) ec70422_1919_1_167 ec70422_1919_1_119 (Nat.mul (nat_lit 20493) ec70422_1919_1_350) (Nat.mul (nat_lit 12800) ec70422_1919_1_244) (ec70422_1919_1_890 ec70422_1919_1_125 ec70422_1919_1_350 (nat_lit 20493) (ec70422_1919_1_856 ec70422_1919_1_21 ec70422_1919_1_125 ec70422_1919_1_253 ec70422_1919_1_1035)) (ec70422_1919_1_891 ec70422_1919_1_76 ec70422_1919_1_244 (nat_lit 12800) (ec70422_1919_1_865 (nat_lit 1) ec70422_1919_1_76 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec70422_1919_1_1089)) (nat_lit 1) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec70422_1919_1_871 ec70422_1919_1_666 ec70422_1919_1_647 Bool.true Bool.false (ec70422_1919_1_893 ec70422_1919_1_630 Bool.true (nat_lit 593) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec70422_1919_1_871 ec70422_1919_1_200 ec70422_1919_1_545 ec70422_1919_1_398 ec70422_1919_1_452 (ec70422_1919_1_891 ec70422_1919_1_125 ec70422_1919_1_327 (nat_lit 69) (ec70422_1919_1_865 ec70422_1919_1_21 ec70422_1919_1_125 ec70422_1919_1_253 ec70422_1919_1_1035)) (ec70422_1919_1_890 ec70422_1919_1_530 ec70422_1919_1_424 (nat_lit 100) (ec70422_1919_1_856 ec70422_1919_1_92 ec70422_1919_1_530 ec70422_1919_1_509 ec70422_1919_1_855)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1)) (ec70422_1919_1_893 ec70422_1919_1_610 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec70422_1919_1_871 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec70422_1919_1_530) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec70422_1919_1_76) ec70422_1919_1_450 ec70422_1919_1_341 (ec70422_1919_1_891 ec70422_1919_1_530 ec70422_1919_1_390 (nat_lit 594) (ec70422_1919_1_865 ec70422_1919_1_92 ec70422_1919_1_530 ec70422_1919_1_509 ec70422_1919_1_855)) (ec70422_1919_1_890 ec70422_1919_1_76 ec70422_1919_1_268 (nat_lit 256) (ec70422_1919_1_856 (nat_lit 1) ec70422_1919_1_76 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec70422_1919_1_1089)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)).1)))))) (ec70422_1919_1_815 ec70422_1919_1_752 Bool.false (nat_lit 1279999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec70422_1919_1_787 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec70422_1919_1_127 ec70422_1919_1_76) ec70422_1919_1_68 ec70422_1919_1_664 ec70422_1919_1_456 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM ec70422_1919_1_787 ec70422_1919_1_127 ec70422_1919_1_76 ec70422_1919_1_495 ec70422_1919_1_301 (ec70422_1919_1_820 ec70422_1919_1_66 ec70422_1919_1_473 (nat_lit 1) (ec70422_1919_1_800 ec70422_1919_1_151 ec70422_1919_1_66 ec70422_1919_1_661 ec70422_1919_1_804)) (ec70422_1919_1_800 (nat_lit 1) ec70422_1919_1_76 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 27090000)) ec70422_1919_1_1112)) (ec70422_1919_1_789 ec70422_1919_1_115 ec70422_1919_1_68 ec70422_1919_1_511 ec70422_1919_1_1026) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 10) (nat_lit 1) (nat_lit 2) (nat_lit 5) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true))))))))

omit [Fintype I] in
theorem ec70422_1919_1_1186 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec70422_1919_1_852 (Nat.add ec70422_1919_1_613 ec70422_1919_1_619) (Bool.or Bool.true Bool.false) :=
  ec70422_1919_1_1178 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec70422_1919_1_852 ec70422_1919_1_568 Bool.false (nat_lit 511) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec70422_1919_1_852 ec70422_1919_1_68 ec70422_1919_1_534 ec70422_1919_1_409 ec70422_1919_1_298 (ec70422_1919_1_869 ec70422_1919_1_110 ec70422_1919_1_68 ec70422_1919_1_708 ec70422_1919_1_844) (ec70422_1919_1_859 ec70422_1919_1_25 ec70422_1919_1_534 ec70422_1919_1_322 ec70422_1919_1_1039) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.false ec70422_1919_1_502 Bool.false (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10)))))

omit [Fintype I] in
theorem ec70422_1919_1_1192 :
    @LT.lt.{0} Real Real.instLT ec70422_1919_1_204 ec70422_1919_1_560 :=
  ec70422_1919_1_239 ec70422_1919_1_759 ec70422_1919_1_813 ec70422_1919_1_204 ec70422_1919_1_560 ec70422_1919_1_334 ec70422_1919_1_389 (ec70422_1919_1_889 ec70422_1919_1_125 ec70422_1919_1_229 (nat_lit 1173) (ec70422_1919_1_859 (nat_lit 1) ec70422_1919_1_125 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8788)) ec70422_1919_1_1100)) (ec70422_1919_1_894 ec70422_1919_1_534 ec70422_1919_1_349 (nat_lit 512) (ec70422_1919_1_869 ec70422_1919_1_25 ec70422_1919_1_534 ec70422_1919_1_322 ec70422_1919_1_1039)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) ec70422_1919_1_1186

omit [Fintype I] in
theorem ec70422_1919_1_1196 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1919_1_835 n) (Nat.add ec70422_1919_1_304 ec70422_1919_1_463) Bool.true :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec70422_1919_1_835 n) ec70422_1919_1_204 ec70422_1919_1_560 ec70422_1919_1_304 ec70422_1919_1_463 (ec70422_1919_1_878 n ec70422_1919_1_125 ec70422_1919_1_226 (nat_lit 1173) (ec70422_1919_1_834 n (nat_lit 1) ec70422_1919_1_125 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8788)) (ec70422_1919_1_1085 n))) (ec70422_1919_1_860 n ec70422_1919_1_534 ec70422_1919_1_418 (nat_lit 512) (ec70422_1919_1_839 n ec70422_1919_1_110 ec70422_1919_1_534 (ec70422_1919_1_503 n) (ec70422_1919_1_824 n))) ec70422_1919_1_1192

omit [Fintype I] in
theorem ec70422_1919_1_1197 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1919_1_835 n) ec70422_1919_1_619 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1919_1_835 n) (Nat.add ec70422_1919_1_613 ec70422_1919_1_619) (Bool.or Bool.true Bool.false) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec70422_1919_1_835 n) ec70422_1919_1_613 ec70422_1919_1_619 Bool.true Bool.false (ec70422_1919_1_1196 n)

omit [Fintype I] in
theorem ec70422_1919_1_1204 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1919_1_835 n) (Nat.add ec70422_1919_1_613 ec70422_1919_1_619) (Bool.or Bool.true Bool.false) :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ ec70422_1919_1_1197 n (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec70422_1919_1_835 n) ec70422_1919_1_568 Bool.false (nat_lit 511) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec70422_1919_1_835 n) ec70422_1919_1_534 (ec70422_1919_1_5 n) ec70422_1919_1_409 ec70422_1919_1_298 (ec70422_1919_1_834 n ec70422_1919_1_110 ec70422_1919_1_534 (ec70422_1919_1_503 n) (ec70422_1919_1_824 n)) (ec70422_1919_1_839 n ec70422_1919_1_25 (ec70422_1919_1_5 n) ec70422_1919_1_322 (ec70422_1919_1_1032 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec70422_1919_1_502 n hn ec70422_1919_1_1146)))

omit [Fintype I] in
theorem ec70422_1919_1_1207 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → @LT.lt.{0} Real Real.instLT ec70422_1919_1_204 (ec70422_1919_1_101 n) :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ ec70422_1919_1_239 (ec70422_1919_1_753 n) ec70422_1919_1_813 ec70422_1919_1_204 (ec70422_1919_1_101 n) ec70422_1919_1_334 ec70422_1919_1_389 (ec70422_1919_1_860 n ec70422_1919_1_125 ec70422_1919_1_229 (nat_lit 1173) (ec70422_1919_1_839 n (nat_lit 1) ec70422_1919_1_125 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8788)) (ec70422_1919_1_1085 n))) (ec70422_1919_1_878 n (ec70422_1919_1_5 n) ec70422_1919_1_349 (nat_lit 512) (ec70422_1919_1_834 n ec70422_1919_1_25 (ec70422_1919_1_5 n) ec70422_1919_1_322 (ec70422_1919_1_1032 n))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec70422_1919_1_1204 n hn)

omit [Fintype I] in
theorem ec70422_1919_1_1209 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1919_1_797 n) (Nat.add ec70422_1919_1_338 ec70422_1919_1_440) Bool.true :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ ec70422_1919_1_828 n ec70422_1919_1_204 (ec70422_1919_1_101 n) ec70422_1919_1_338 ec70422_1919_1_440 (ec70422_1919_1_818 n ec70422_1919_1_125 ec70422_1919_1_248 (nat_lit 1173) (ec70422_1919_1_778 n (nat_lit 1) ec70422_1919_1_125 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 930736592912384)) (ec70422_1919_1_1093 n))) (ec70422_1919_1_816 n (ec70422_1919_1_5 n) ec70422_1919_1_404 (nat_lit 512) (ec70422_1919_1_780 n ec70422_1919_1_80 (ec70422_1919_1_5 n) (ec70422_1919_1_699 n) (ec70422_1919_1_791 n))) (ec70422_1919_1_1207 n hn)

omit [Fintype I] in
theorem ec70422_1919_1_1210 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1919_1_797 n) (Nat.mul (Nat.succ (nat_lit 137438953471)) ec70422_1919_1_598) Bool.true :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ ec70422_1919_1_812 n ec70422_1919_1_598 Bool.true (nat_lit 137438953471) (ec70422_1919_1_1209 n hn)

omit [Fintype I] in
theorem ec70422_1919_1_1211 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1919_1_797 n) ec70422_1919_1_620 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1919_1_797 n) (Nat.add ec70422_1919_1_654 ec70422_1919_1_620) (Bool.or Bool.true Bool.true) :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ ec70422_1919_1_830 n ec70422_1919_1_654 ec70422_1919_1_620 Bool.true Bool.true (ec70422_1919_1_1210 n hn)

omit [Fintype I] in
theorem ec70422_1919_1_1229 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → Not (@LE.le.{0} Real Real.instLE ec70422_1919_1_502 (ec70422_1919_1_249 n)) → False :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) (h : Not (@LE.le.{0} Real Real.instLE ec70422_1919_1_502 (ec70422_1919_1_249 n))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 930736592912384) ec70422_1919_1_134 (ec70422_1919_1_747 n) (Nat.add ec70422_1919_1_901 ec70422_1919_1_742) (ec70422_1919_1_830 n ec70422_1919_1_901 ec70422_1919_1_742 Bool.true Bool.true (ec70422_1919_1_1211 n hn (ec70422_1919_1_812 n ec70422_1919_1_578 Bool.true (nat_lit 511) (ec70422_1919_1_828 n (ec70422_1919_1_539 n) ec70422_1919_1_190 ec70422_1919_1_399 ec70422_1919_1_355 (ec70422_1919_1_818 n (ec70422_1919_1_506 n) ec70422_1919_1_302 (nat_lit 2147483648) (ec70422_1919_1_778 n ec70422_1919_1_63 (ec70422_1919_1_506 n) ec70422_1919_1_354 (ec70422_1919_1_1030 n))) (ec70422_1919_1_816 n ec70422_1919_1_125 ec70422_1919_1_216 (nat_lit 34360262661) (ec70422_1919_1_1109 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 146031116308) ec70422_1919_1_160 (ec70422_1919_1_908 n) (Nat.add ec70422_1919_1_579 ec70422_1919_1_729) (ec70422_1919_1_539 n) ec70422_1919_1_190 (Nat.mul (nat_lit 2147483648) ec70422_1919_1_402) (Nat.mul (nat_lit 34360262661) ec70422_1919_1_264) (ec70422_1919_1_944 n (ec70422_1919_1_506 n) ec70422_1919_1_402 (nat_lit 2147483648) (ec70422_1919_1_934 n ec70422_1919_1_98 (ec70422_1919_1_506 n) (ec70422_1919_1_681 n) (ec70422_1919_1_930 n))) (ec70422_1919_1_948 n ec70422_1919_1_125 ec70422_1919_1_264 (nat_lit 34360262661) (ec70422_1919_1_937 n (nat_lit 1) ec70422_1919_1_125 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 146031116308)) (ec70422_1919_1_1107 n))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec70422_1919_1_938 n) ec70422_1919_1_579 ec70422_1919_1_729 Bool.true Bool.true (ec70422_1919_1_940 n (ec70422_1919_1_513 n) ec70422_1919_1_174 ec70422_1919_1_414 ec70422_1919_1_364 (ec70422_1919_1_948 n (ec70422_1919_1_484 n) ec70422_1919_1_296 (nat_lit 32768) (ec70422_1919_1_937 n ec70422_1919_1_18 (ec70422_1919_1_484 n) ec70422_1919_1_292 (ec70422_1919_1_1056 n))) (ec70422_1919_1_980 n (nat_lit 524293) (ec70422_1919_1_1130 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 2359316) ec70422_1919_1_143 (ec70422_1919_1_911 n) (Nat.add ec70422_1919_1_586 ec70422_1919_1_629) (ec70422_1919_1_513 n) ec70422_1919_1_174 (Nat.mul (nat_lit 32768) ec70422_1919_1_382) (Nat.mul (nat_lit 524293) ec70422_1919_1_224) (ec70422_1919_1_953 n (ec70422_1919_1_484 n) ec70422_1919_1_382 (nat_lit 32768) (ec70422_1919_1_942 n ec70422_1919_1_113 (ec70422_1919_1_484 n) (ec70422_1919_1_707 n) (ec70422_1919_1_952 n))) (ec70422_1919_1_954 n ec70422_1919_1_125 ec70422_1919_1_224 (nat_lit 524293) (ec70422_1919_1_947 n (nat_lit 1) ec70422_1919_1_125 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2359316)) (ec70422_1919_1_1110 n))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec70422_1919_1_950 n) ec70422_1919_1_586 ec70422_1919_1_629 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec70422_1919_1_950 n) (ec70422_1919_1_549 n) ec70422_1919_1_174 ec70422_1919_1_417 ec70422_1919_1_348 (ec70422_1919_1_954 n (ec70422_1919_1_531 n) ec70422_1919_1_287 (nat_lit 32768) (ec70422_1919_1_947 n ec70422_1919_1_37 (ec70422_1919_1_531 n) ec70422_1919_1_310 (ec70422_1919_1_1059 n))) (ec70422_1919_1_953 n ec70422_1919_1_125 ec70422_1919_1_263 (nat_lit 524293) (ec70422_1919_1_942 n (nat_lit 1) ec70422_1919_1_125 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2359316)) (ec70422_1919_1_1110 n))) (ec70422_1919_1_250 (ec70422_1919_1_917 n) ec70422_1919_1_916 (ec70422_1919_1_549 n) ec70422_1919_1_174 ec70422_1919_1_465 ec70422_1919_1_297 (ec70422_1919_1_963 n (ec70422_1919_1_531 n) ec70422_1919_1_394 (nat_lit 32768) (ec70422_1919_1_959 n ec70422_1919_1_88 (ec70422_1919_1_531 n) (ec70422_1919_1_696 n) (ec70422_1919_1_957 n))) (ec70422_1919_1_965 n ec70422_1919_1_125 ec70422_1919_1_255 (nat_lit 524293) (ec70422_1919_1_958 n (nat_lit 1) ec70422_1919_1_125 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4456492)) (ec70422_1919_1_1114 n))) (nat_lit 1) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec70422_1919_1_956 n) ec70422_1919_1_540 ec70422_1919_1_727 Bool.true Bool.true (ec70422_1919_1_964 n (ec70422_1919_1_494 n) ec70422_1919_1_201 ec70422_1919_1_344 ec70422_1919_1_293 (ec70422_1919_1_958 n ec70422_1919_1_58 (ec70422_1919_1_494 n) ec70422_1919_1_295 (ec70422_1919_1_1060 n)) (ec70422_1919_1_985 n (nat_lit 10) (ec70422_1919_1_1131 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS (ec70422_1919_1_494 n) (ec70422_1919_1_249 n) ec70422_1919_1_201 (ec70422_1919_1_17 n hn) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW (ec70422_1919_1_249 n) ec70422_1919_1_502 ec70422_1919_1_201 (ec70422_1919_1_514 (ec70422_1919_1_249 n) h) ec70422_1919_1_897))) (ec70422_1919_1_964 n (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec70422_1919_1_531 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70422_1919_1_494 n) ec70422_1919_1_206) ec70422_1919_1_462 ec70422_1919_1_553 (ec70422_1919_1_965 n (ec70422_1919_1_531 n) ec70422_1919_1_383 (nat_lit 65536) (ec70422_1919_1_958 n ec70422_1919_1_88 (ec70422_1919_1_531 n) (ec70422_1919_1_696 n) (ec70422_1919_1_957 n))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec70422_1919_1_956 n) (ec70422_1919_1_494 n) ec70422_1919_1_206 ec70422_1919_1_357 ec70422_1919_1_311 (ec70422_1919_1_959 n ec70422_1919_1_58 (ec70422_1919_1_494 n) ec70422_1919_1_295 (ec70422_1919_1_1060 n)) (ec70422_1919_1_985 n (nat_lit 1048576) (ec70422_1919_1_1131 n))) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec70422_1919_1_494 n)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec70422_1919_1_494 n) (ec70422_1919_1_489 n).1)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec70422_1919_1_950 n) ec70422_1919_1_580 Bool.false (nat_lit 32767) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec70422_1919_1_950 n) (ec70422_1919_1_484 n) (ec70422_1919_1_531 n) ec70422_1919_1_396 ec70422_1919_1_289 (ec70422_1919_1_947 n ec70422_1919_1_113 (ec70422_1919_1_484 n) (ec70422_1919_1_707 n) (ec70422_1919_1_952 n)) (ec70422_1919_1_942 n ec70422_1919_1_37 (ec70422_1919_1_531 n) ec70422_1919_1_310 (ec70422_1919_1_1059 n)) (ec70422_1919_1_489 n).2))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec70422_1919_1_938 n) ec70422_1919_1_724 Bool.true (nat_lit 32767) (ec70422_1919_1_940 n (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec70422_1919_1_506 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70422_1919_1_484 n) ec70422_1919_1_206) ec70422_1919_1_442 ec70422_1919_1_558 (ec70422_1919_1_948 n (ec70422_1919_1_506 n) ec70422_1919_1_429 (nat_lit 65536) (ec70422_1919_1_937 n ec70422_1919_1_98 (ec70422_1919_1_506 n) (ec70422_1919_1_681 n) (ec70422_1919_1_930 n))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec70422_1919_1_938 n) (ec70422_1919_1_484 n) ec70422_1919_1_206 ec70422_1919_1_351 ec70422_1919_1_331 (ec70422_1919_1_934 n ec70422_1919_1_18 (ec70422_1919_1_484 n) ec70422_1919_1_292 (ec70422_1919_1_1056 n)) (ec70422_1919_1_980 n (nat_lit 1048576) (ec70422_1919_1_1130 n))) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec70422_1919_1_484 n)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules n ec70422_1919_1_111 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 32))).1)))))))) (ec70422_1919_1_830 n ec70422_1919_1_435 ec70422_1919_1_645 Bool.true Bool.false (ec70422_1919_1_812 n ec70422_1919_1_340 Bool.true (nat_lit 143623437940223) (ec70422_1919_1_828 n OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70422_1919_1_125 (nat_lit 0) ec70422_1919_1_216 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec70422_1919_1_797 n)) (ec70422_1919_1_1109 n) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec70422_1919_1_812 n ec70422_1919_1_618 Bool.false (nat_lit 1099511627775) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec70422_1919_1_797 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) (ec70422_1919_1_5 n)) (ec70422_1919_1_506 n) ec70422_1919_1_464 ec70422_1919_1_319 (ec70422_1919_1_818 n (ec70422_1919_1_5 n) ec70422_1919_1_386 (nat_lit 64) (ec70422_1919_1_778 n ec70422_1919_1_80 (ec70422_1919_1_5 n) (ec70422_1919_1_699 n) (ec70422_1919_1_791 n))) (ec70422_1919_1_780 n ec70422_1919_1_63 (ec70422_1919_1_506 n) ec70422_1919_1_354 (ec70422_1919_1_1030 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false n ec70422_1919_1_111 (@Eq.refl.{1} Bool Bool.true)).2.2.1)))) (@Eq.refl.{1} Bool Bool.true)

omit [Fintype I] in
theorem ec70422_1919_1_1230 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → @LE.le.{0} Real Real.instLE ec70422_1919_1_502 (ec70422_1919_1_249 n) :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ @Classical.byContradiction (@LE.le.{0} Real Real.instLE ec70422_1919_1_502 (ec70422_1919_1_249 n)) (ec70422_1919_1_1229 n hn)

omit [Fintype I] in
theorem ec70422_1919_1_1231 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec70422_1919_1_249 n) (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))) (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (ec70422_1919_1_249 n)) :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.tower_room (ec70422_1919_1_249 n) (ec70422_1919_1_1230 n hn)

omit [Fintype I] in
theorem ec70422_1919_1_1232 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → @LE.le.{0} Real (@Preorder.toLE.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddGroupWithOne.toAddGroup.{0} Real (@Ring.toAddGroupWithOne.{0} Real Real.instRing))))) ec70422_1919_1_502 (ec70422_1919_1_249 n)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@Ring.toSemiring.{0} Real Real.instRing))))) :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ @Mathlib.Tactic.Linarith.sub_nonpos_of_le.{0} Real Real.instRing Real.partialOrder Real.instIsOrderedRing ec70422_1919_1_502 (ec70422_1919_1_249 n) (ec70422_1919_1_1230 n hn)

omit [Fintype I] in
theorem ec70422_1919_1_1233 :
    ∀ (n : Real) (m : Nat), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec70422_1919_1_179 (ec70422_1919_1_249 n)) (ec70422_1919_1_73 m) → @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (Real.exp (ec70422_1919_1_523 n ec70422_1919_1_111)) (ec70422_1919_1_73 m) :=
  fun (n : Real) (m : Nat) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ @LE.le.trans.{0} Real Real.instPreorder (Real.exp (ec70422_1919_1_523 n ec70422_1919_1_111)) (ec70422_1919_1_179 (ec70422_1919_1_249 n)) (ec70422_1919_1_73 m) (ec70422_1919_1_1231 n hn)

omit [Fintype I] in
theorem ec70422_1919_1_1234 :
    ∀ (n : Real) (m : Nat), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → @LE.le.{0} Real Real.instLE (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 6) (instOfNatNat (nat_lit 6))) n) (@Nat.cast.{0} Real Real.instNatCast m) → @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (Real.exp (ec70422_1919_1_523 n ec70422_1919_1_111)) (ec70422_1919_1_73 m) :=
  fun (n : Real) (m : Nat) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) (hm : @LE.le.{0} Real Real.instLE (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 6) (instOfNatNat (nat_lit 6))) n) (@Nat.cast.{0} Real Real.instNatCast m)) ↦ ec70422_1919_1_1233 n m hn hm

omit [Fintype I] in
theorem ec70422_1919_1_1239 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → @LT.lt.{0} Real (@Preorder.toLT.{0} Real (@PartialOrder.toPreorder.{0} Real (@LinearOrder.toPartialOrder.{0} Real Real.linearOrder))) (ec70422_1919_1_249 n) ec70422_1919_1_432 → False :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) (a : @LT.lt.{0} Real (@Preorder.toLT.{0} Real (@PartialOrder.toPreorder.{0} Real (@LinearOrder.toPartialOrder.{0} Real Real.linearOrder))) (ec70422_1919_1_249 n) ec70422_1919_1_432) ↦ @Mathlib.Tactic.Linarith.lt_irrefl.{0} Real Real.instPreorder ec70422_1919_1_131 (@Eq.mp.{0} (@LT.lt.{0} Real (@Preorder.toLT.{0} Real ec70422_1919_1_24) (ec70422_1919_1_1048 n) ec70422_1919_1_369) (@LT.lt.{0} Real (@Preorder.toLT.{0} Real ec70422_1919_1_24) ec70422_1919_1_131 ec70422_1919_1_369) (@ec70422_1919_1_14 (ec70422_1919_1_1048 n) ec70422_1919_1_131 (fun (_a : Real) ↦ @LT.lt.{0} Real (@Preorder.toLT.{0} Real ec70422_1919_1_24) _a ec70422_1919_1_369) (@Mathlib.Tactic.Ring.of_eq.{1} Real (ec70422_1919_1_1048 n) ec70422_1919_1_131 ec70422_1919_1_373 (@ec70422_1919_1_13 (ec70422_1919_1_1019 n) (ec70422_1919_1_1012 n) (ec70422_1919_1_737 n) (ec70422_1919_1_1011 n) ec70422_1919_1_373 (@ec70422_1919_1_13 ec70422_1919_1_973 ec70422_1919_1_684 (ec70422_1919_1_722 n) (ec70422_1919_1_1010 n) (ec70422_1919_1_1012 n) (@Mathlib.Tactic.Ring.Common.mul_congr.{0} Real Real.instCommSemiring ec70422_1919_1_731 (ec70422_1919_1_384 ec70422_1919_1_371 ec70422_1919_1_373) ec70422_1919_1_617 ec70422_1919_1_682 ec70422_1919_1_684 (@ec70422_1919_1_19 ec70422_1919_1_731 (nat_lit 9) (@ec70422_1919_1_142 ec70422_1919_1_731 (nat_lit 9) ec70422_1919_1_474)) (@Mathlib.Tactic.Ring.Common.neg_congr.{0} Real Real.commRing ec70422_1919_1_437 ec70422_1919_1_718 ec70422_1919_1_682 (@ec70422_1919_1_19 ec70422_1919_1_437 (nat_lit 1) (@ec70422_1919_1_142 ec70422_1919_1_437 (nat_lit 1) ec70422_1919_1_138)) ec70422_1919_1_1055) (@Mathlib.Tactic.Ring.Common.add_mul.{0} Real Real.instCommSemiring ec70422_1919_1_371 ec70422_1919_1_373 ec70422_1919_1_682 ec70422_1919_1_684 ec70422_1919_1_373 ec70422_1919_1_684 (@Mathlib.Tactic.Ring.Common.mul_add.{0} Real Real.instCommSemiring ec70422_1919_1_371 ec70422_1919_1_276 ec70422_1919_1_373 ec70422_1919_1_275 ec70422_1919_1_373 ec70422_1919_1_684 (@Mathlib.Meta.NormNum.IsInt.to_raw_eq.{0} Real (ec70422_1919_1_388 ec70422_1919_1_371 ec70422_1919_1_276) (Int.negOfNat (nat_lit 9)) ec70422_1919_1_120 (@Mathlib.Meta.NormNum.isInt_mul.{0} Real ec70422_1919_1_120 ec70422_1919_1_485 ec70422_1919_1_371 ec70422_1919_1_276 (Int.ofNat (nat_lit 9)) (Int.negOfNat (nat_lit 1)) (Int.negOfNat (nat_lit 9)) (ec70422_1919_1_71 ec70422_1919_1_485) (@ec70422_1919_1_164 ec70422_1919_1_371 (nat_lit 9) (ec70422_1919_1_325 (nat_lit 9))) ec70422_1919_1_272 (@Eq.refl.{1} Int (Int.negOfNat (nat_lit 9))))) (@Mathlib.Tactic.Ring.Common.mul_zero.{0} Real Real.instCommSemiring ec70422_1919_1_371) ec70422_1919_1_723) (@Mathlib.Tactic.Ring.Common.zero_mul.{0} Real Real.instCommSemiring ec70422_1919_1_682) ec70422_1919_1_723)) (@ec70422_1919_1_36 (ec70422_1919_1_249 n) (ec70422_1919_1_983 n) ec70422_1919_1_432 ec70422_1919_1_718 (ec70422_1919_1_1010 n) (ec70422_1919_1_1141 n) (@ec70422_1919_1_19 ec70422_1919_1_432 (nat_lit 1) (@ec70422_1919_1_142 ec70422_1919_1_432 (nat_lit 1) ec70422_1919_1_138)) (@ec70422_1919_1_52 (ec70422_1919_1_983 n) ec70422_1919_1_718 ec70422_1919_1_682 (ec70422_1919_1_1010 n) ec70422_1919_1_1055 (@Mathlib.Tactic.Ring.Common.add_pf_add_gt.{0} Real Real.instCommSemiring (ec70422_1919_1_983 n) ec70422_1919_1_373 (ec70422_1919_1_983 n) ec70422_1919_1_276 (ec70422_1919_1_15 (ec70422_1919_1_983 n))))) (@Mathlib.Tactic.Ring.Common.add_pf_add_overlap.{0} Real Real.instCommSemiring ec70422_1919_1_275 ec70422_1919_1_373 ec70422_1919_1_276 (ec70422_1919_1_983 n) ec70422_1919_1_277 (ec70422_1919_1_983 n) (@Mathlib.Meta.NormNum.IsInt.to_raw_eq.{0} Real (ec70422_1919_1_556 ec70422_1919_1_276) (Int.negOfNat (nat_lit 10)) ec70422_1919_1_120 (@ec70422_1919_1_525 ec70422_1919_1_275 ec70422_1919_1_276 (Int.negOfNat (nat_lit 9)) (Int.negOfNat (nat_lit 1)) (Int.negOfNat (nat_lit 10)) ec70422_1919_1_477 (ec70422_1919_1_196 (Int.negOfNat (nat_lit 9))) ec70422_1919_1_272 (@Eq.refl.{1} Int (Int.negOfNat (nat_lit 10))))) (ec70422_1919_1_41 (ec70422_1919_1_983 n)))) (@ec70422_1919_1_36 ec70422_1919_1_502 ec70422_1919_1_711 (ec70422_1919_1_249 n) (ec70422_1919_1_983 n) (ec70422_1919_1_1011 n) (@ec70422_1919_1_19 ec70422_1919_1_502 (nat_lit 10) ec70422_1919_1_739) (ec70422_1919_1_1141 n) (@ec70422_1919_1_52 ec70422_1919_1_711 (ec70422_1919_1_983 n) (ec70422_1919_1_976 n) (ec70422_1919_1_1011 n) (@ec70422_1919_1_60 (ec70422_1919_1_910 n) ec70422_1919_1_373 (ec70422_1919_1_905 n) ec70422_1919_1_373 (@Mathlib.Tactic.Ring.Common.neg_mul.{0} Real Real.commRing (ec70422_1919_1_249 n) ec70422_1919_1_367 ec70422_1919_1_370 ec70422_1919_1_276 ec70422_1919_1_1024) ec70422_1919_1_53) (@Mathlib.Tactic.Ring.Common.add_pf_add_lt.{0} Real Real.instCommSemiring ec70422_1919_1_373 (ec70422_1919_1_976 n) (ec70422_1919_1_976 n) ec70422_1919_1_374 (ec70422_1919_1_41 (ec70422_1919_1_976 n))))) (@ec70422_1919_1_30 ec70422_1919_1_277 (ec70422_1919_1_983 n) ec70422_1919_1_374 (ec70422_1919_1_976 n) ec70422_1919_1_373 (@ec70422_1919_1_195 (ec70422_1919_1_561 ec70422_1919_1_374) (nat_lit 0) (@ec70422_1919_1_525 ec70422_1919_1_277 ec70422_1919_1_374 (Int.negOfNat (nat_lit 10)) (Int.ofNat (nat_lit 10)) (Int.ofNat (nat_lit 0)) ec70422_1919_1_477 (ec70422_1919_1_196 (Int.negOfNat (nat_lit 10))) (@ec70422_1919_1_164 ec70422_1919_1_374 (nat_lit 10) (ec70422_1919_1_325 (nat_lit 10))) ec70422_1919_1_69)) (@ec70422_1919_1_30 (ec70422_1919_1_910 n) ec70422_1919_1_373 (ec70422_1919_1_905 n) ec70422_1919_1_373 ec70422_1919_1_373 (@Mathlib.Tactic.Ring.Common.add_overlap_pf_zero.{0} Real Real.instCommSemiring ec70422_1919_1_370 ec70422_1919_1_276 (ec70422_1919_1_249 n) ec70422_1919_1_367 (@ec70422_1919_1_195 (ec70422_1919_1_569 ec70422_1919_1_276) (nat_lit 0) (@ec70422_1919_1_525 ec70422_1919_1_370 ec70422_1919_1_276 (Int.ofNat (nat_lit 1)) (Int.negOfNat (nat_lit 1)) (Int.ofNat (nat_lit 0)) ec70422_1919_1_477 ec70422_1919_1_672 ec70422_1919_1_272 ec70422_1919_1_69))) (ec70422_1919_1_41 ec70422_1919_1_373)))) (@Mathlib.Tactic.Ring.cast_zero.{0} Real Real.instCommSemiring ec70422_1919_1_131 ec70422_1919_1_527))) (@Mathlib.Tactic.Linarith.add_lt_of_neg_of_le.{0} Real Real.semiring Real.partialOrder Real.instIsStrictOrderedRing (ec70422_1919_1_77 (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real ec70422_1919_1_26)) ec70422_1919_1_899 (ec70422_1919_1_722 n)) (ec70422_1919_1_737 n) ec70422_1919_1_369 (@Mathlib.Tactic.Linarith.add_neg.{0} Real Real.semiring Real.partialOrder Real.instIsStrictOrderedRing ec70422_1919_1_899 (ec70422_1919_1_722 n) (@Mathlib.Tactic.Linarith.mul_neg.{0} Real Real.instRing Real.partialOrder Real.instIsStrictOrderedRing ec70422_1919_1_617 ec70422_1919_1_504 (@neg_neg_of_pos.{0} Real Real.instAddCommGroup Real.partialOrder Real.instIsOrderedAddMonoid ec70422_1919_1_437 (@Mathlib.Tactic.Linarith.zero_lt_one.{0} Real Real.semiring Real.partialOrder Real.instIsStrictOrderedRing)) (@Mathlib.Meta.NormNum.isNat_lt_true.{0} Real Real.semiring Real.partialOrder Real.instIsOrderedRing (@FloorSemiring.instCharZero.{0} Real ec70422_1919_1_43 Real.partialOrder ec70422_1919_1_86) ec70422_1919_1_131 ec70422_1919_1_504 (nat_lit 0) (nat_lit 9) ec70422_1919_1_527 (@ec70422_1919_1_142 ec70422_1919_1_504 (nat_lit 9) ec70422_1919_1_474) (@Eq.refl.{1} Bool Bool.false))) (@Mathlib.Tactic.Linarith.sub_neg_of_lt.{0} Real Real.instRing Real.partialOrder Real.instIsOrderedRing (ec70422_1919_1_249 n) ec70422_1919_1_432 a)) (ec70422_1919_1_1232 n hn)))

omit [Fintype I] in
theorem ec70422_1919_1_1240 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → @LE.le.{0} Real (@Preorder.toLE.{0} Real (@PartialOrder.toPreorder.{0} Real (@LinearOrder.toPartialOrder.{0} Real Real.linearOrder))) ec70422_1919_1_432 (ec70422_1919_1_249 n) :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ @le_of_not_gt.{0} Real Real.linearOrder ec70422_1919_1_432 (ec70422_1919_1_249 n) (ec70422_1919_1_1239 n hn)

omit [Fintype I] in
theorem ec70422_1919_1_1241 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → @LE.le.{0} Nat instLENat ec70422_1919_1_107 ec70422_1919_1_111 → @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@MonoidWithZero.toMonoid.{0} Real Real.instMonoidWithZero)))) (ec70422_1919_1_249 n) ec70422_1919_1_107) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@MonoidWithZero.toMonoid.{0} Real Real.instMonoidWithZero)))) (ec70422_1919_1_249 n) ec70422_1919_1_111) :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ @pow_le_pow_right₀.{0} Real Real.instMonoidWithZero Real.instPreorder (ec70422_1919_1_249 n) ec70422_1919_1_107 ec70422_1919_1_111 Real.instZeroLEOneClass (@IsOrderedRing.toPosMulMono.{0} Real Real.semiring Real.partialOrder Real.instIsOrderedRing) (ec70422_1919_1_1240 n hn)

omit [Fintype I] in
theorem ec70422_1919_1_1242 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@MonoidWithZero.toMonoid.{0} Real Real.instMonoidWithZero)))) (ec70422_1919_1_249 n) ec70422_1919_1_107) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@MonoidWithZero.toMonoid.{0} Real Real.instMonoidWithZero)))) (ec70422_1919_1_249 n) ec70422_1919_1_111) :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ ec70422_1919_1_1241 n hn (@of_decide_eq_true (@LE.le.{0} Nat instLENat ec70422_1919_1_107 ec70422_1919_1_111) ec70422_1919_1_321 ((by (try delta Decidable.decide LE.le instLENat OfNat.ofNat instOfNatNat Nat.decLe); exact (@Eq.refl.{1} Bool Bool.true))))

omit [Fintype I] in
theorem ec70422_1919_1_1243 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → @LE.le.{0} Real Real.instLE (ec70422_1919_1_596 n) (ec70422_1919_1_643 n) :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ @Iff.mpr (@LE.le.{0} Real Real.instLE (ec70422_1919_1_596 n) (ec70422_1919_1_643 n)) (@LE.le.{0} Real Real.instLE (ec70422_1919_1_595 n) (ec70422_1919_1_623 n)) (@Real.exp_le_exp (ec70422_1919_1_595 n) (ec70422_1919_1_623 n)) (ec70422_1919_1_1242 n hn)

omit [Fintype I] in
theorem ec70422_1919_1_1244 :
    ∀ (n : Real) (m : Nat), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec70422_1919_1_643 n) (ec70422_1919_1_73 m) → @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec70422_1919_1_596 n) (ec70422_1919_1_73 m) :=
  fun (n : Real) (m : Nat) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ @le_trans.{0} Real Real.instPreorder (ec70422_1919_1_596 n) (ec70422_1919_1_643 n) (ec70422_1919_1_73 m) (ec70422_1919_1_1243 n hn)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_1250 :
    Real → (I : Type) → Fintype.{0} I → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (n : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1919_1_1065 n I ec_h0

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_1260 :
    Real → (I : Type) → Fintype.{0} I → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 86512) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 86512) ec70422_1919_1_381) :=
  fun (n : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1919_1_1025 n I ec_h0

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_1263 :
    Real → (I : Type) → Fintype.{0} I → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 86512) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 86512) ec70422_1919_1_451) :=
  fun (n : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1919_1_1042 n I ec_h0

omit [Fintype I] in
theorem ec70422_1919_1_1270 :
    ∀ (n : Real) (m : Nat), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → @LE.le.{0} Real Real.instLE (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 6) (instOfNatNat (nat_lit 6))) n) (@Nat.cast.{0} Real Real.instNatCast m) → @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec70422_1919_1_596 n) (ec70422_1919_1_73 m) :=
  fun (n : Real) (m : Nat) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) (hm : @LE.le.{0} Real Real.instLE (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 6) (instOfNatNat (nat_lit 6))) n) (@Nat.cast.{0} Real Real.instNatCast m)) ↦ ec70422_1919_1_1244 n m hn (ec70422_1919_1_1234 n m hn hm)

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts
end


