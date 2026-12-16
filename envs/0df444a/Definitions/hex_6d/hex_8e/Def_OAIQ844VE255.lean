-- Prove2me | Definitions.hex_6d.hex_8e.Def_OAIQ844VE255
-- name    : OAIQ844VE255
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T19:19:01.459684+00:00
-- url     : https://prove2.me/theorems/6d8e13ba-0c3e-5717-b061-6cdafdb2a3e4
-- title:
--   Definitions bundle OAIQ844VE255 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 491 declarations of OpenAI's Lean: 491 theorems.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Obstruction_ProbeBounds`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/ProbeBounds.lean), [`EffectiveVojta_Obstruction_TaylorProbes`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TaylorProbes.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE237`, `OAIQ844VE240`, `OAIQ844VE241`, `OAIQ844VE242` and `OAIQ844VE243` of this split.
--
--   **Imported by** (directly, in this split): the bundle `OAIQ844VE270`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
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
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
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
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_c2.hex_0b.Def_OAIQ844VE237
import Definitions.hex_07.hex_f7.Def_OAIQ844VE240
import Definitions.hex_3b.hex_7e.Def_OAIQ844VE241
import Definitions.hex_37.hex_af.Def_OAIQ844VE242
import Definitions.hex_f9.hex_4f.Def_OAIQ844VE243

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_TaylorProbes
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Taylor probes

We specialize the integer probes used in the bounded-degree Vojta inequality.
The two blocks have different multipliers and degree bounds. The final
obstruction uses only a subset of the Taylor columns.
-/

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement

open Real (exp)
open OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction (Plan J)
open OAI.NumberTheory.Transcendence.PolyAction

variable (g : JetAgreement)

variable (T : ℕ)

theorem ec96553_3747_1_2638 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2616 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_83 g)) ec96553_3747_1_1158 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2616 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (ec96553_3747_1_83 g))) (Nat.mul n ec96553_3747_1_1158) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_2619 g T (ec96553_3747_1_83 g) ec96553_3747_1_1158

theorem ec96553_3747_1_2813 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec96553_3747_1_365 g T) (ec96553_3747_1_570 g)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ (ec96553_3747_1_399 g T (ec96553_3747_1_570 g)).1 (ec96553_3747_1_2725 g T hT) (ec96553_3747_1_2801 g)

theorem ec96553_3747_1_2843 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18782552352) ec96553_3747_1_894 (ec96553_3747_1_2748 g T a)) (ec96553_3747_1_541 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_894 ec96553_3747_1_837) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2753 g T a ec96553_3747_1_837 (ec96553_3747_1_541 g T a) (ec96553_3747_1_2719 g T a) (ec96553_3747_1_2826 g T a)

theorem ec96553_3747_1_2850 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2674 g T a) (ec96553_3747_1_947 g T) ec96553_3747_1_1483 → @Eq.{1} Real (ec96553_3747_1_947 g T) (ec96553_3747_1_762 g T) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) (Nat.add ec96553_3747_1_1512 ec96553_3747_1_1483) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2707 g T a (ec96553_3747_1_762 g T) (ec96553_3747_1_947 g T) ec96553_3747_1_1512 ec96553_3747_1_1483 (ec96553_3747_1_2675 g T a ec96553_3747_1_788 (ec96553_3747_1_762 g T) (ec96553_3747_1_2632 g T a) (ec96553_3747_1_2816 g T a))

theorem ec96553_3747_1_2857 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2616 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_559 g))) ec96553_3747_1_1435 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec96553_3747_1_2616 g T) (ec96553_3747_1_559 g) ec96553_3747_1_1435 (ec96553_3747_1_2614 g T ec96553_3747_1_724 (ec96553_3747_1_559 g) (ec96553_3747_1_2549 g T) (ec96553_3747_1_2828 g T))

theorem ec96553_3747_1_2861 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 75121819984) ec96553_3747_1_843 (ec96553_3747_1_2659 g T a)) (ec96553_3747_1_541 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_843 ec96553_3747_1_767) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2682 g T a ec96553_3747_1_767 (ec96553_3747_1_541 g T a) (ec96553_3747_1_2608 g T a) (ec96553_3747_1_2833 g T a)

theorem ec96553_3747_1_2876 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5145136) ec96553_3747_1_796 (ec96553_3747_1_2605 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_106 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_796 ec96553_3747_1_711) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_2617 g T ec96553_3747_1_711 (ec96553_3747_1_106 g) (ec96553_3747_1_2528 g T) (ec96553_3747_1_2838 g T)

theorem ec96553_3747_1_2877 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5145136) ec96553_3747_1_796 (ec96553_3747_1_2605 g T)) (ec96553_3747_1_106 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_796 ec96553_3747_1_711) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_2614 g T ec96553_3747_1_711 (ec96553_3747_1_106 g) (ec96553_3747_1_2528 g T) (ec96553_3747_1_2838 g T)

theorem ec96553_3747_1_2885 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2755 g T a) ec96553_3747_1_217 ec96553_3747_1_955 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2755 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_3747_1_541 g T a) ec96553_3747_1_217) (Nat.add ec96553_3747_1_1580 ec96553_3747_1_955) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2762 g T a (ec96553_3747_1_541 g T a) ec96553_3747_1_217 ec96553_3747_1_1580 ec96553_3747_1_955 (ec96553_3747_1_2843 g T a)

theorem ec96553_3747_1_2887 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2616 g T) (ec96553_3747_1_593 g) ec96553_3747_1_1379 → @Eq.{1} Real (ec96553_3747_1_593 g) (ec96553_3747_1_576 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) (Nat.add ec96553_3747_1_1435 ec96553_3747_1_1379) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_2625 g T (ec96553_3747_1_576 g) (ec96553_3747_1_593 g) ec96553_3747_1_1435 ec96553_3747_1_1379 (ec96553_3747_1_2857 g T)

theorem ec96553_3747_1_2888 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2773 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_559 g))) ec96553_3747_1_1607 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2776 g T a (ec96553_3747_1_559 g) ec96553_3747_1_1607 (ec96553_3747_1_2849 g T a)

theorem ec96553_3747_1_2895 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2773 g T a) (ec96553_3747_1_246 g) ec96553_3747_1_2054 → @Eq.{1} Real (ec96553_3747_1_559 g) (ec96553_3747_1_246 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) (Nat.add ec96553_3747_1_1603 ec96553_3747_1_2054) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2786 g T a (ec96553_3747_1_559 g) (ec96553_3747_1_246 g) ec96553_3747_1_1603 ec96553_3747_1_2054 (ec96553_3747_1_2847 g T a)

theorem ec96553_3747_1_2900 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2616 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec96553_3747_1_106 g))) (Nat.mul (nat_lit 3) ec96553_3747_1_1427) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_2619 g T (ec96553_3747_1_106 g) ec96553_3747_1_1427 (nat_lit 3) (ec96553_3747_1_2876 g T)

theorem ec96553_3747_1_2902 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2674 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec96553_3747_1_541 g T a)) (Nat.mul (nat_lit 2) ec96553_3747_1_1500) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2713 g T a (ec96553_3747_1_541 g T a) ec96553_3747_1_1500 (nat_lit 2) (ec96553_3747_1_2861 g T a)

theorem ec96553_3747_1_2912 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2674 g T a) ec96553_3747_1_217 ec96553_3747_1_938 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2674 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_3747_1_541 g T a) ec96553_3747_1_217) (Nat.add ec96553_3747_1_1500 ec96553_3747_1_938) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2684 g T a (ec96553_3747_1_541 g T a) ec96553_3747_1_217 ec96553_3747_1_1500 ec96553_3747_1_938 (ec96553_3747_1_2861 g T a)

theorem ec96553_3747_1_2934 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 75121819984) ec96553_3747_1_843 (ec96553_3747_1_2659 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_947 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_843 ec96553_3747_1_756) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2675 g T a ec96553_3747_1_756 (ec96553_3747_1_947 g T) (ec96553_3747_1_2599 g T a) (ec96553_3747_1_2866 g T a)

theorem ec96553_3747_1_2936 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 75121819984) ec96553_3747_1_843 (ec96553_3747_1_2659 g T a)) (ec96553_3747_1_947 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_843 ec96553_3747_1_756) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2682 g T a ec96553_3747_1_756 (ec96553_3747_1_947 g T) (ec96553_3747_1_2599 g T a) (ec96553_3747_1_2866 g T a)

theorem ec96553_3747_1_2943 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2616 g T) (ec96553_3747_1_479 g) ec96553_3747_1_1352 → @Eq.{1} Real (ec96553_3747_1_479 g) (ec96553_3747_1_170 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) (Nat.add ec96553_3747_1_1438 ec96553_3747_1_1352) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_2625 g T (ec96553_3747_1_170 g) (ec96553_3747_1_479 g) ec96553_3747_1_1438 ec96553_3747_1_1352 (ec96553_3747_1_2900 g T)

theorem ec96553_3747_1_2944 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @LE.le.{0} Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec96553_3747_1_1191 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec96553_3747_1_1191 g T a) (ec96553_3747_1_2942 g T a)

theorem ec96553_3747_1_2945 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec96553_3747_1_1191 g T a))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 3) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec96553_3747_1_541 g T a))) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) (ec96553_3747_1_1191 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 3) (ec96553_3747_1_541 g T a)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_158 (ec96553_3747_1_1191 g T a) (ec96553_3747_1_541 g T a) (ec96553_3747_1_2942 g T a)

theorem ec96553_3747_1_2947 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat.{0} Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec96553_3747_1_1191 g T a))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_3747_1_1191 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat.{0} Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.true (ec96553_3747_1_1191 g T a)).2.1 (ec96553_3747_1_2944 g T a)

theorem ec96553_3747_1_2949 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2773 g T a) (ec96553_3747_1_593 g) ec96553_3747_1_1589 → @Eq.{1} Real (ec96553_3747_1_593 g) (ec96553_3747_1_576 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) (Nat.add ec96553_3747_1_1607 ec96553_3747_1_1589) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2783 g T a (ec96553_3747_1_576 g) (ec96553_3747_1_593 g) ec96553_3747_1_1607 ec96553_3747_1_1589 (ec96553_3747_1_2888 g T a)

theorem ec96553_3747_1_2968 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5145136) ec96553_3747_1_796 (ec96553_3747_1_2605 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_593 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_796 ec96553_3747_1_669) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_2617 g T ec96553_3747_1_669 (ec96553_3747_1_593 g) (ec96553_3747_1_2508 g T) (ec96553_3747_1_2924 g T)

theorem ec96553_3747_1_2969 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5145136) ec96553_3747_1_796 (ec96553_3747_1_2605 g T)) (ec96553_3747_1_593 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_796 ec96553_3747_1_669) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_2614 g T ec96553_3747_1_669 (ec96553_3747_1_593 g) (ec96553_3747_1_2508 g T) (ec96553_3747_1_2924 g T)

theorem ec96553_3747_1_2972 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2773 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec96553_3747_1_106 g))) (Nat.mul (nat_lit 3) ec96553_3747_1_1600) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2780 g T a (ec96553_3747_1_106 g) ec96553_3747_1_1600 (nat_lit 3) (ec96553_3747_1_2927 g T a)

theorem ec96553_3747_1_2973 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2674 g T a) (ec96553_3747_1_1363 g T) ec96553_3747_1_1223 → @Eq.{1} Real (ec96553_3747_1_1363 g T) (ec96553_3747_1_947 g T) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) (Nat.add ec96553_3747_1_1487 ec96553_3747_1_1223) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2707 g T a (ec96553_3747_1_947 g T) (ec96553_3747_1_1363 g T) ec96553_3747_1_1487 ec96553_3747_1_1223 (ec96553_3747_1_2934 g T a)

theorem ec96553_3747_1_2991 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 75121819984) ec96553_3747_1_843 (ec96553_3747_1_2659 g T a)) ec96553_3747_1_85 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_843 ec96553_3747_1_718) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2682 g T a ec96553_3747_1_718 ec96553_3747_1_85 (ec96553_3747_1_2583 g T a) (ec96553_3747_1_2931 g T a)

theorem ec96553_3747_1_2995 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 75121819984) ec96553_3747_1_843 (ec96553_3747_1_2659 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec96553_3747_1_85) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_843 ec96553_3747_1_718) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2675 g T a ec96553_3747_1_718 ec96553_3747_1_85 (ec96553_3747_1_2583 g T a) (ec96553_3747_1_2931 g T a)

theorem ec96553_3747_1_3000 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2616 g T) (ec96553_3747_1_713 g) ec96553_3747_1_1341 → @Eq.{1} Real (ec96553_3747_1_713 g) (ec96553_3747_1_593 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) (Nat.add ec96553_3747_1_1384 ec96553_3747_1_1341) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_2625 g T (ec96553_3747_1_593 g) (ec96553_3747_1_713 g) ec96553_3747_1_1384 ec96553_3747_1_1341 (ec96553_3747_1_2968 g T)

theorem ec96553_3747_1_3011 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5145136) ec96553_3747_1_796 (ec96553_3747_1_2605 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_479 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_796 ec96553_3747_1_650) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_2617 g T ec96553_3747_1_650 (ec96553_3747_1_479 g) (ec96553_3747_1_2488 g T) (ec96553_3747_1_2970 g T)

theorem ec96553_3747_1_3012 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5145136) ec96553_3747_1_796 (ec96553_3747_1_2605 g T)) (ec96553_3747_1_479 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_796 ec96553_3747_1_650) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_2614 g T ec96553_3747_1_650 (ec96553_3747_1_479 g) (ec96553_3747_1_2488 g T) (ec96553_3747_1_2970 g T)

theorem ec96553_3747_1_3019 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2773 g T a) (ec96553_3747_1_479 g) ec96553_3747_1_1581 → @Eq.{1} Real (ec96553_3747_1_479 g) (ec96553_3747_1_170 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) (Nat.add ec96553_3747_1_1605 ec96553_3747_1_1581) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2783 g T a (ec96553_3747_1_170 g) (ec96553_3747_1_479 g) ec96553_3747_1_1605 ec96553_3747_1_1581 (ec96553_3747_1_2972 g T a)

theorem ec96553_3747_1_3026 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2674 g T a) ec96553_3747_1_160 ec96553_3747_1_1402 → @Eq.{1} Real ec96553_3747_1_85 ec96553_3747_1_160 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) (Nat.add ec96553_3747_1_1472 ec96553_3747_1_1402) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2691 g T a ec96553_3747_1_85 ec96553_3747_1_160 ec96553_3747_1_1472 ec96553_3747_1_1402 (ec96553_3747_1_2995 g T a)

theorem ec96553_3747_1_3044 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 75121819984) ec96553_3747_1_843 (ec96553_3747_1_2659 g T a)) (ec96553_3747_1_559 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_843 ec96553_3747_1_710) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2682 g T a ec96553_3747_1_710 (ec96553_3747_1_559 g) (ec96553_3747_1_2554 g T a) (ec96553_3747_1_2993 g T a)

theorem ec96553_3747_1_3045 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 75121819984) ec96553_3747_1_843 (ec96553_3747_1_2659 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_559 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_843 ec96553_3747_1_710) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2675 g T a ec96553_3747_1_710 (ec96553_3747_1_559 g) (ec96553_3747_1_2554 g T a) (ec96553_3747_1_2993 g T a)

theorem ec96553_3747_1_3058 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5145136) ec96553_3747_1_796 (ec96553_3747_1_2605 g T)) (ec96553_3747_1_713 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_796 ec96553_3747_1_634) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_2614 g T ec96553_3747_1_634 (ec96553_3747_1_713 g) (ec96553_3747_1_2462 g T) (ec96553_3747_1_3013 g T)

theorem ec96553_3747_1_3066 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) (Nat.add ec96553_3747_1_1573 ec96553_3747_1_1533) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3062 g T a (ec96553_3747_1_2331 g T)

theorem ec96553_3747_1_3078 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2674 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_559 g))) ec96553_3747_1_1460 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec96553_3747_1_2674 g T a) (ec96553_3747_1_559 g) ec96553_3747_1_1460 (ec96553_3747_1_3044 g T a)

theorem ec96553_3747_1_3083 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2674 g T a) (ec96553_3747_1_246 g) ec96553_3747_1_1941 → @Eq.{1} Real (ec96553_3747_1_559 g) (ec96553_3747_1_246 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) (Nat.add ec96553_3747_1_1450 ec96553_3747_1_1941) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2691 g T a (ec96553_3747_1_559 g) (ec96553_3747_1_246 g) ec96553_3747_1_1450 ec96553_3747_1_1941 (ec96553_3747_1_3045 g T a)

theorem ec96553_3747_1_3090 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5145136) ec96553_3747_1_796 (ec96553_3747_1_2605 g T)) (ec96553_3747_1_510 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_796 ec96553_3747_1_615) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_2614 g T ec96553_3747_1_615 (ec96553_3747_1_510 g) (ec96553_3747_1_2448 g T) (ec96553_3747_1_3057 g T)

theorem ec96553_3747_1_3091 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5145136) ec96553_3747_1_796 (ec96553_3747_1_2605 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_510 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_796 ec96553_3747_1_615) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_2617 g T ec96553_3747_1_615 (ec96553_3747_1_510 g) (ec96553_3747_1_2448 g T) (ec96553_3747_1_3057 g T)

theorem ec96553_3747_1_3095 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 75121819984) ec96553_3747_1_843 (ec96553_3747_1_2659 g T a)) (ec96553_3747_1_593 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_843 ec96553_3747_1_692) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2682 g T a ec96553_3747_1_692 (ec96553_3747_1_593 g) (ec96553_3747_1_2531 g T a) (ec96553_3747_1_3047 g T a)

theorem ec96553_3747_1_3097 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 75121819984) ec96553_3747_1_843 (ec96553_3747_1_2659 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_593 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_843 ec96553_3747_1_692) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2675 g T a ec96553_3747_1_692 (ec96553_3747_1_593 g) (ec96553_3747_1_2531 g T a) (ec96553_3747_1_3047 g T a)

theorem ec96553_3747_1_3113 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) (Nat.mul (Nat.succ (nat_lit 1)) ec96553_3747_1_2081) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2747 g T a ec96553_3747_1_2081 Bool.false (nat_lit 1) (ec96553_3747_1_3066 g T a)

theorem ec96553_3747_1_3115 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2674 g T a) (ec96553_3747_1_593 g) ec96553_3747_1_1446 → @Eq.{1} Real (ec96553_3747_1_593 g) (ec96553_3747_1_576 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) (Nat.add ec96553_3747_1_1460 ec96553_3747_1_1446) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2707 g T a (ec96553_3747_1_576 g) (ec96553_3747_1_593 g) ec96553_3747_1_1460 ec96553_3747_1_1446 (ec96553_3747_1_3078 g T a)

theorem ec96553_3747_1_3122 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2773 g T a) (ec96553_3747_1_713 g) ec96553_3747_1_1498 → @Eq.{1} Real (ec96553_3747_1_713 g) (ec96553_3747_1_593 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) (Nat.add ec96553_3747_1_1591 ec96553_3747_1_1498) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2783 g T a (ec96553_3747_1_593 g) (ec96553_3747_1_713 g) ec96553_3747_1_1591 ec96553_3747_1_1498 (ec96553_3747_1_3071 g T a)

theorem ec96553_3747_1_3127 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2616 g T) (ec96553_3747_1_488 g) ec96553_3747_1_1366 → @Eq.{1} Real (ec96553_3747_1_510 g) (ec96553_3747_1_488 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) (Nat.add ec96553_3747_1_1315 ec96553_3747_1_1366) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_2620 g T (ec96553_3747_1_510 g) (ec96553_3747_1_488 g) ec96553_3747_1_1315 ec96553_3747_1_1366 (ec96553_3747_1_3091 g T)

theorem ec96553_3747_1_3129 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real (ec96553_3747_1_947 g T) (ec96553_3747_1_762 g T) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) (Nat.add ec96553_3747_1_1512 ec96553_3747_1_1483) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2850 g T a (ec96553_3747_1_2936 g T a)

theorem ec96553_3747_1_3136 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2674 g T a) (ec96553_3747_1_713 g) ec96553_3747_1_1420 → @Eq.{1} Real (ec96553_3747_1_713 g) (ec96553_3747_1_593 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) (Nat.add ec96553_3747_1_1437 ec96553_3747_1_1420) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2707 g T a (ec96553_3747_1_593 g) (ec96553_3747_1_713 g) ec96553_3747_1_1437 ec96553_3747_1_1420 (ec96553_3747_1_3097 g T a)

theorem ec96553_3747_1_3148 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) (Nat.add ec96553_3747_1_1512 ec96553_3747_1_1483) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3129 g T a (ec96553_3747_1_2331 g T)

theorem ec96553_3747_1_3165 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 75121819984) ec96553_3747_1_843 (ec96553_3747_1_2659 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_713 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_843 ec96553_3747_1_664) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2675 g T a ec96553_3747_1_664 (ec96553_3747_1_713 g) (ec96553_3747_1_2516 g T a) (ec96553_3747_1_3100 g T a)

theorem ec96553_3747_1_3170 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 75121819984) ec96553_3747_1_843 (ec96553_3747_1_2659 g T a)) (ec96553_3747_1_713 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_843 ec96553_3747_1_664) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2682 g T a ec96553_3747_1_664 (ec96553_3747_1_713 g) (ec96553_3747_1_2516 g T a) (ec96553_3747_1_3100 g T a)

theorem ec96553_3747_1_3171 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) ec96553_3747_1_2294 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) (Nat.add ec96553_3747_1_2084 ec96553_3747_1_2294) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2744 g T a ec96553_3747_1_2084 ec96553_3747_1_2294 Bool.false Bool.false (ec96553_3747_1_3113 g T a)

theorem ec96553_3747_1_3174 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2616 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec96553_3747_1_89) (Nat.mul (nat_lit 2) ec96553_3747_1_1297) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_2622 g T ec96553_3747_1_89 ec96553_3747_1_1297 (nat_lit 2) (ec96553_3747_1_3135 g T)

theorem ec96553_3747_1_3194 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5145136) ec96553_3747_1_796 (ec96553_3747_1_2605 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_642 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_796 ec96553_3747_1_565) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_2617 g T ec96553_3747_1_565 (ec96553_3747_1_642 g) (ec96553_3747_1_2411 g T) (ec96553_3747_1_3134 g T)

theorem ec96553_3747_1_3204 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2616 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec96553_3747_1_93) ec96553_3747_1_987 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2616 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec96553_3747_1_162 ec96553_3747_1_93)) (Nat.add ec96553_3747_1_1309 ec96553_3747_1_987) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_2621 g T ec96553_3747_1_162 ec96553_3747_1_93 ec96553_3747_1_1309 ec96553_3747_1_987 (ec96553_3747_1_3175 g T)

theorem ec96553_3747_1_3210 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 75121819984) ec96553_3747_1_843 (ec96553_3747_1_2659 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_800 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_843 ec96553_3747_1_648) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2675 g T a ec96553_3747_1_648 (ec96553_3747_1_800 g T a) (ec96553_3747_1_2492 g T a) (ec96553_3747_1_3164 g T a)

theorem ec96553_3747_1_3219 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2616 g T) (ec96553_3747_1_510 g) ec96553_3747_1_1307 → @Eq.{1} Real (ec96553_3747_1_642 g) (ec96553_3747_1_510 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) (Nat.add ec96553_3747_1_1256 ec96553_3747_1_1307) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_2620 g T (ec96553_3747_1_642 g) (ec96553_3747_1_510 g) ec96553_3747_1_1256 ec96553_3747_1_1307 (ec96553_3747_1_3194 g T)

theorem ec96553_3747_1_3220 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real (ec96553_3747_1_593 g) (ec96553_3747_1_576 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) (Nat.add ec96553_3747_1_1435 ec96553_3747_1_1379) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_2887 g T (ec96553_3747_1_2969 g T)

theorem ec96553_3747_1_3221 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) (Nat.add ec96553_3747_1_1435 ec96553_3747_1_1379) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_3220 g T (ec96553_3747_1_563 g)

theorem ec96553_3747_1_3231 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5145136) ec96553_3747_1_796 (ec96553_3747_1_2605 g T)) (ec96553_3747_1_462 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_796 ec96553_3747_1_547) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_2614 g T ec96553_3747_1_547 (ec96553_3747_1_462 g) (ec96553_3747_1_2382 g T) (ec96553_3747_1_3193 g T)

theorem ec96553_3747_1_3252 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) (Nat.mul (Nat.succ (nat_lit 127)) ec96553_3747_1_1952) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_2626 g T ec96553_3747_1_1952 Bool.false (nat_lit 127) (ec96553_3747_1_3221 g T)

theorem ec96553_3747_1_3257 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2674 g T a) (ec96553_3747_1_557 g T a) ec96553_3747_1_1521 → @Eq.{1} Real (ec96553_3747_1_800 g T a) (ec96553_3747_1_557 g T a) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) (Nat.add ec96553_3747_1_1403 ec96553_3747_1_1521) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2691 g T a (ec96553_3747_1_800 g T a) (ec96553_3747_1_557 g T a) ec96553_3747_1_1403 ec96553_3747_1_1521 (ec96553_3747_1_3210 g T a)

theorem ec96553_3747_1_3265 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5145136) ec96553_3747_1_796 (ec96553_3747_1_2605 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_464 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_796 ec96553_3747_1_536) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_2617 g T ec96553_3747_1_536 (ec96553_3747_1_464 g) (ec96553_3747_1_2358 g T) (ec96553_3747_1_3232 g T)

theorem ec96553_3747_1_3266 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5145136) ec96553_3747_1_796 (ec96553_3747_1_2605 g T)) (ec96553_3747_1_464 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_796 ec96553_3747_1_536) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_2614 g T ec96553_3747_1_536 (ec96553_3747_1_464 g) (ec96553_3747_1_2358 g T) (ec96553_3747_1_3232 g T)

theorem ec96553_3747_1_3274 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 75121819984) ec96553_3747_1_843 (ec96553_3747_1_2659 g T a)) ec96553_3747_1_89 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_843 ec96553_3747_1_624) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2682 g T a ec96553_3747_1_624 ec96553_3747_1_89 (ec96553_3747_1_2473 g T a) (ec96553_3747_1_3217 g T a)

theorem ec96553_3747_1_3288 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) ec96553_3747_1_1951 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) (Nat.add ec96553_3747_1_1960 ec96553_3747_1_1951) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_2623 g T ec96553_3747_1_1960 ec96553_3747_1_1951 Bool.false Bool.false (ec96553_3747_1_3252 g T)

theorem ec96553_3747_1_3306 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2616 g T) (ec96553_3747_1_106 g) ec96553_3747_1_1424 → @Eq.{1} Real (ec96553_3747_1_106 g) (ec96553_3747_1_464 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) (Nat.add ec96553_3747_1_1198 ec96553_3747_1_1424) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_2625 g T (ec96553_3747_1_464 g) (ec96553_3747_1_106 g) ec96553_3747_1_1198 ec96553_3747_1_1424 (ec96553_3747_1_3265 g T)

theorem ec96553_3747_1_3312 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2674 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec96553_3747_1_89) (Nat.mul (nat_lit 2) ec96553_3747_1_1375) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2713 g T a ec96553_3747_1_89 ec96553_3747_1_1375 (nat_lit 2) (ec96553_3747_1_3274 g T a)

theorem ec96553_3747_1_3328 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real (ec96553_3747_1_479 g) (ec96553_3747_1_170 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) (Nat.add ec96553_3747_1_1438 ec96553_3747_1_1352) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_2943 g T (ec96553_3747_1_3012 g T)

theorem ec96553_3747_1_3331 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) (Nat.add ec96553_3747_1_1438 ec96553_3747_1_1352) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_3328 g T (ec96553_3747_1_381 g)

theorem ec96553_3747_1_3357 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5145136) ec96553_3747_1_796 (ec96553_3747_1_2605 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_83 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_796 ec96553_3747_1_499) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_2617 g T ec96553_3747_1_499 (ec96553_3747_1_83 g) (ec96553_3747_1_2322 g T) (ec96553_3747_1_3309 g T)

theorem ec96553_3747_1_3368 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real ec96553_3747_1_85 ec96553_3747_1_160 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) (Nat.add ec96553_3747_1_1458 ec96553_3747_1_1303) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_2620 g T ec96553_3747_1_85 ec96553_3747_1_160 ec96553_3747_1_1458 ec96553_3747_1_1303 (ec96553_3747_1_2617 g T ec96553_3747_1_745 ec96553_3747_1_85 (ec96553_3747_1_2564 g T) (ec96553_3747_1_2811 g T)) (ec96553_3747_1_3174 g T)

theorem ec96553_3747_1_3369 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) (Nat.add ec96553_3747_1_1458 ec96553_3747_1_1303) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_3368 g T ec96553_3747_1_210

theorem ec96553_3747_1_3374 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) (Nat.mul (Nat.succ (nat_lit 127)) ec96553_3747_1_1947) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_2626 g T ec96553_3747_1_1947 Bool.false (nat_lit 127) (ec96553_3747_1_3331 g T)

theorem ec96553_3747_1_3398 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 75121819984) ec96553_3747_1_843 (ec96553_3747_1_2659 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_462 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_843 ec96553_3747_1_587) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2675 g T a ec96553_3747_1_587 (ec96553_3747_1_462 g) (ec96553_3747_1_2438 g T a) (ec96553_3747_1_3343 g T a)

theorem ec96553_3747_1_3402 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 75121819984) ec96553_3747_1_843 (ec96553_3747_1_2659 g T a)) (ec96553_3747_1_462 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_843 ec96553_3747_1_587) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2682 g T a ec96553_3747_1_587 (ec96553_3747_1_462 g) (ec96553_3747_1_2438 g T a) (ec96553_3747_1_3343 g T a)

theorem ec96553_3747_1_3403 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2616 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) (ec96553_3747_1_83 g))) (Nat.mul (nat_lit 100) ec96553_3747_1_1158) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_2638 g T (nat_lit 100) (ec96553_3747_1_3357 g T)

theorem ec96553_3747_1_3404 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2616 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec96553_3747_1_83 g))) (Nat.mul (nat_lit 4) ec96553_3747_1_1158) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_2638 g T (nat_lit 4) (ec96553_3747_1_3357 g T)

theorem ec96553_3747_1_3411 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) (Nat.mul (Nat.succ (nat_lit 127)) ec96553_3747_1_1944) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_2626 g T ec96553_3747_1_1944 Bool.false (nat_lit 127) (ec96553_3747_1_3369 g T)

theorem ec96553_3747_1_3426 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real (ec96553_3747_1_593 g) (ec96553_3747_1_576 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) (Nat.add ec96553_3747_1_1607 ec96553_3747_1_1589) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2949 g T a (ec96553_3747_1_3072 g T a)

theorem ec96553_3747_1_3430 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) (Nat.add ec96553_3747_1_1607 ec96553_3747_1_1589) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3426 g T a (ec96553_3747_1_563 g)

theorem ec96553_3747_1_3432 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2616 g T) (ec96553_3747_1_464 g) ec96553_3747_1_1201 → @Eq.{1} Real (ec96553_3747_1_464 g) (ec96553_3747_1_155 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) (Nat.add ec96553_3747_1_1173 ec96553_3747_1_1201) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_2625 g T (ec96553_3747_1_155 g) (ec96553_3747_1_464 g) ec96553_3747_1_1173 ec96553_3747_1_1201 (ec96553_3747_1_3404 g T)

theorem ec96553_3747_1_3433 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2616 g T) (ec96553_3747_1_462 g) ec96553_3747_1_1245 → @Eq.{1} Real (ec96553_3747_1_462 g) (ec96553_3747_1_163 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) (Nat.add ec96553_3747_1_1179 ec96553_3747_1_1245) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_2625 g T (ec96553_3747_1_163 g) (ec96553_3747_1_462 g) ec96553_3747_1_1179 ec96553_3747_1_1245 (ec96553_3747_1_3403 g T)

theorem ec96553_3747_1_3436 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2674 g T a) (ec96553_3747_1_91 g) ec96553_3747_1_1314 → @LE.le.{0} Real Real.instLE (ec96553_3747_1_462 g) (ec96553_3747_1_91 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) (Nat.add ec96553_3747_1_1342 ec96553_3747_1_1314) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2698 g T a (ec96553_3747_1_462 g) (ec96553_3747_1_91 g) ec96553_3747_1_1342 ec96553_3747_1_1314 (ec96553_3747_1_3398 g T a)

theorem ec96553_3747_1_3439 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18782552352) ec96553_3747_1_894 (ec96553_3747_1_2748 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_1113 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_894 ec96553_3747_1_672) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2752 g T a ec96553_3747_1_672 (ec96553_3747_1_1113 g) (ec96553_3747_1_2550 g T a) (ec96553_3747_1_3364 g T a)

theorem ec96553_3747_1_3454 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 75121819984) ec96553_3747_1_843 (ec96553_3747_1_2659 g T a)) (ec96553_3747_1_91 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_843 ec96553_3747_1_568) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2682 g T a ec96553_3747_1_568 (ec96553_3747_1_91 g) (ec96553_3747_1_2427 g T a) (ec96553_3747_1_3395 g T a)

theorem ec96553_3747_1_3458 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 75121819984) ec96553_3747_1_843 (ec96553_3747_1_2659 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_91 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_843 ec96553_3747_1_568) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2675 g T a ec96553_3747_1_568 (ec96553_3747_1_91 g) (ec96553_3747_1_2427 g T a) (ec96553_3747_1_3395 g T a)

theorem ec96553_3747_1_3461 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real (ec96553_3747_1_713 g) (ec96553_3747_1_593 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) (Nat.add ec96553_3747_1_1384 ec96553_3747_1_1341) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_3000 g T (ec96553_3747_1_3058 g T)

theorem ec96553_3747_1_3466 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) (Nat.add ec96553_3747_1_1384 ec96553_3747_1_1341) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_3461 g T (ec96553_3747_1_1957 g)

theorem ec96553_3747_1_3470 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) (Nat.mul (Nat.succ (nat_lit 63)) ec96553_3747_1_2117) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2781 g T a ec96553_3747_1_2117 Bool.false (nat_lit 63) (ec96553_3747_1_3430 g T a)

theorem ec96553_3747_1_3484 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2755 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_91 g)) ec96553_3747_1_1343 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2755 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_3747_1_1113 g) (ec96553_3747_1_91 g))) (Nat.add ec96553_3747_1_1457 ec96553_3747_1_1343) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2756 g T a (ec96553_3747_1_1113 g) (ec96553_3747_1_91 g) ec96553_3747_1_1457 ec96553_3747_1_1343 (ec96553_3747_1_3439 g T a)

theorem ec96553_3747_1_3485 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2674 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_154 T)) ec96553_3747_1_1261 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2674 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_3747_1_91 g) (ec96553_3747_1_154 T))) (Nat.add ec96553_3747_1_1316 ec96553_3747_1_1261) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2706 g T a (ec96553_3747_1_91 g) (ec96553_3747_1_154 T) ec96553_3747_1_1316 ec96553_3747_1_1261 (ec96553_3747_1_3458 g T a)

theorem ec96553_3747_1_3490 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) (Nat.mul (Nat.succ (nat_lit 127)) ec96553_3747_1_1925) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_2626 g T ec96553_3747_1_1925 Bool.false (nat_lit 127) (ec96553_3747_1_3466 g T)

theorem ec96553_3747_1_3491 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 75121819984) ec96553_3747_1_843 (ec96553_3747_1_2659 g T a)) (ec96553_3747_1_83 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_843 ec96553_3747_1_554) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2682 g T a ec96553_3747_1_554 (ec96553_3747_1_83 g) (ec96553_3747_1_2409 g T a) (ec96553_3747_1_3451 g T a)

theorem ec96553_3747_1_3494 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 75121819984) ec96553_3747_1_843 (ec96553_3747_1_2659 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_83 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_843 ec96553_3747_1_554) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2675 g T a ec96553_3747_1_554 (ec96553_3747_1_83 g) (ec96553_3747_1_2409 g T a) (ec96553_3747_1_3451 g T a)

theorem ec96553_3747_1_3513 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5145136) ec96553_3747_1_796 (ec96553_3747_1_2605 g T)) ec96553_3747_1_84 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_796 ec96553_3747_1_398) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_2614 g T ec96553_3747_1_398 ec96553_3747_1_84 (ec96553_3747_1_1988 g T) (ec96553_3747_1_3477 g T)

theorem ec96553_3747_1_3522 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) ec96553_3747_1_2092 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) (Nat.add ec96553_3747_1_2128 ec96553_3747_1_2092) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2785 g T a ec96553_3747_1_2128 ec96553_3747_1_2092 Bool.false Bool.false (ec96553_3747_1_3470 g T a)

theorem ec96553_3747_1_3523 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) ec96553_3747_1_1958 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) (Nat.add ec96553_3747_1_1935 ec96553_3747_1_1958) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_2623 g T ec96553_3747_1_1935 ec96553_3747_1_1958 Bool.false Bool.false (ec96553_3747_1_3490 g T)

theorem ec96553_3747_1_3526 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2674 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) (ec96553_3747_1_83 g))) (Nat.mul (nat_lit 100) ec96553_3747_1_1298) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2708 g T a (ec96553_3747_1_83 g) ec96553_3747_1_1298 (nat_lit 100) (ec96553_3747_1_3494 g T a)

theorem ec96553_3747_1_3529 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2674 g T a) ec96553_3747_1_85 ec96553_3747_1_1480 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2674 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_3747_1_83 g) ec96553_3747_1_85) (Nat.add ec96553_3747_1_1280 ec96553_3747_1_1480) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2684 g T a (ec96553_3747_1_83 g) ec96553_3747_1_85 ec96553_3747_1_1280 ec96553_3747_1_1480 (ec96553_3747_1_3491 g T a)

theorem ec96553_3747_1_3538 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2616 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec96553_3747_1_84) (Nat.mul (nat_lit 256) ec96553_3747_1_1034) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_2622 g T ec96553_3747_1_84 ec96553_3747_1_1034 (nat_lit 256) (ec96553_3747_1_3513 g T)

theorem ec96553_3747_1_3542 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 75121819984) ec96553_3747_1_843 (ec96553_3747_1_2659 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_154 T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_843 ec96553_3747_1_535) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2675 g T a ec96553_3747_1_535 (ec96553_3747_1_154 T) (ec96553_3747_1_2391 g T a) (ec96553_3747_1_3492 g T a)

theorem ec96553_3747_1_3556 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real (ec96553_3747_1_510 g) (ec96553_3747_1_488 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) (Nat.add ec96553_3747_1_1315 ec96553_3747_1_1366) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_3127 g T (ec96553_3747_1_3011 g T)

theorem ec96553_3747_1_3558 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) (Nat.add ec96553_3747_1_1315 ec96553_3747_1_1366) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_3556 g T (ec96553_3747_1_482 g)

theorem ec96553_3747_1_3563 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real (ec96553_3747_1_800 g T a) (ec96553_3747_1_557 g T a) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) (Nat.add ec96553_3747_1_1403 ec96553_3747_1_1521) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3257 g T a (ec96553_3747_1_2902 g T a)

theorem ec96553_3747_1_3572 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real (ec96553_3747_1_106 g) (ec96553_3747_1_464 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) (Nat.add ec96553_3747_1_1198 ec96553_3747_1_1424) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_3306 g T (ec96553_3747_1_2877 g T)

theorem ec96553_3747_1_3573 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) (Nat.add ec96553_3747_1_1198 ec96553_3747_1_1424) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_3572 g T (ec96553_3747_1_523 g)

theorem ec96553_3747_1_3583 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real (ec96553_3747_1_479 g) (ec96553_3747_1_170 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) (Nat.add ec96553_3747_1_1605 ec96553_3747_1_1581) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3019 g T a (ec96553_3747_1_3161 g T a)

theorem ec96553_3747_1_3584 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) (Nat.add ec96553_3747_1_1605 ec96553_3747_1_1581) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3583 g T a (ec96553_3747_1_381 g)

theorem ec96553_3747_1_3588 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) (Nat.mul (Nat.succ (nat_lit 127)) ec96553_3747_1_1900) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_2626 g T ec96553_3747_1_1900 Bool.false (nat_lit 127) (ec96553_3747_1_3558 g T)

theorem ec96553_3747_1_3590 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) (Nat.add ec96553_3747_1_1403 ec96553_3747_1_1521) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3563 g T a (ec96553_3747_1_2598 g T a)

theorem ec96553_3747_1_3606 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) (Nat.mul (Nat.succ (nat_lit 383)) ec96553_3747_1_1894) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_2626 g T ec96553_3747_1_1894 Bool.false (nat_lit 383) (ec96553_3747_1_3573 g T)

theorem ec96553_3747_1_3607 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2773 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec96553_3747_1_87) ec96553_3747_1_1523 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2773 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_3747_1_713 g) ec96553_3747_1_87)) (Nat.add ec96553_3747_1_1499 ec96553_3747_1_1523) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2782 g T a (ec96553_3747_1_713 g) ec96553_3747_1_87 ec96553_3747_1_1499 ec96553_3747_1_1523 (ec96553_3747_1_3561 g T a)

theorem ec96553_3747_1_3626 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) (Nat.mul (Nat.succ (nat_lit 7)) ec96553_3747_1_2010) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2696 g T a ec96553_3747_1_2010 Bool.false (nat_lit 7) (ec96553_3747_1_3590 g T a)

theorem ec96553_3747_1_3627 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18782552352) ec96553_3747_1_894 (ec96553_3747_1_2748 g T a)) (ec96553_3747_1_1221 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_894 ec96553_3747_1_616) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2753 g T a ec96553_3747_1_616 (ec96553_3747_1_1221 g) (ec96553_3747_1_2479 g T a) (ec96553_3747_1_3569 g T a)

theorem ec96553_3747_1_3629 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18782552352) ec96553_3747_1_894 (ec96553_3747_1_2748 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_1221 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_894 ec96553_3747_1_616) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2752 g T a ec96553_3747_1_616 (ec96553_3747_1_1221 g) (ec96553_3747_1_2479 g T a) (ec96553_3747_1_3569 g T a)

theorem ec96553_3747_1_3630 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) (Nat.mul (Nat.succ (nat_lit 63)) ec96553_3747_1_2110) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2781 g T a ec96553_3747_1_2110 Bool.false (nat_lit 63) (ec96553_3747_1_3584 g T a)

theorem ec96553_3747_1_3633 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real (ec96553_3747_1_593 g) (ec96553_3747_1_576 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) (Nat.add ec96553_3747_1_1460 ec96553_3747_1_1446) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3115 g T a (ec96553_3747_1_3095 g T a)

theorem ec96553_3747_1_3638 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) (Nat.add ec96553_3747_1_1460 ec96553_3747_1_1446) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3633 g T a (ec96553_3747_1_563 g)

theorem ec96553_3747_1_3648 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 75121819984) ec96553_3747_1_843 (ec96553_3747_1_2659 g T a)) (ec96553_3747_1_1331 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_843 ec96553_3747_1_496) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2682 g T a ec96553_3747_1_496 (ec96553_3747_1_1331 g T) (ec96553_3747_1_2256 g T a) (ec96553_3747_1_3598 g T a)

theorem ec96553_3747_1_3661 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) (Nat.add ec96553_3747_1_1440 ec96553_3747_1_1568) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3620 g T a (ec96553_3747_1_2598 g T a)

theorem ec96553_3747_1_3668 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5145136) ec96553_3747_1_796 (ec96553_3747_1_2605 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec96553_3747_1_468) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_796 ec96553_3747_1_131) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_2617 g T ec96553_3747_1_131 ec96553_3747_1_468 (ec96553_3747_1_572 g T) (ec96553_3747_1_3656 g T)

theorem ec96553_3747_1_3672 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) ec96553_3747_1_2048 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) (Nat.add ec96553_3747_1_2023 ec96553_3747_1_2048) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2714 g T a ec96553_3747_1_2023 ec96553_3747_1_2048 Bool.false Bool.false (ec96553_3747_1_3626 g T a)

theorem ec96553_3747_1_3675 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2773 g T a) (ec96553_3747_1_488 g) ec96553_3747_1_1583 → @Eq.{1} Real (ec96553_3747_1_510 g) (ec96553_3747_1_488 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) (Nat.add ec96553_3747_1_1494 ec96553_3747_1_1583) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2786 g T a (ec96553_3747_1_510 g) (ec96553_3747_1_488 g) ec96553_3747_1_1494 ec96553_3747_1_1583 (ec96553_3747_1_3618 g T a)

theorem ec96553_3747_1_3677 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) (Nat.mul (Nat.succ (nat_lit 2097151)) ec96553_3747_1_1982) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2696 g T a ec96553_3747_1_1982 Bool.false (nat_lit 2097151) (ec96553_3747_1_3638 g T a)

theorem ec96553_3747_1_3680 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2674 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec96553_3747_1_1331 g T)) (Nat.mul (nat_lit 2) ec96553_3747_1_1194) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2713 g T a (ec96553_3747_1_1331 g T) ec96553_3747_1_1194 (nat_lit 2) (ec96553_3747_1_3648 g T a)

theorem ec96553_3747_1_3683 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2755 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_154 T)) ec96553_3747_1_1284 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2755 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_3747_1_1221 g) (ec96553_3747_1_154 T))) (Nat.add ec96553_3747_1_1396 ec96553_3747_1_1284) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2756 g T a (ec96553_3747_1_1221 g) (ec96553_3747_1_154 T) ec96553_3747_1_1396 ec96553_3747_1_1284 (ec96553_3747_1_3629 g T a)

theorem ec96553_3747_1_3702 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18782552352) ec96553_3747_1_894 (ec96553_3747_1_2748 g T a)) (ec96553_3747_1_1365 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_894 ec96553_3747_1_592) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2753 g T a ec96553_3747_1_592 (ec96553_3747_1_1365 g T) (ec96553_3747_1_2447 g T a) (ec96553_3747_1_3628 g T a)

theorem ec96553_3747_1_3714 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) (Nat.mul (Nat.succ (nat_lit 7)) ec96553_3747_1_2045) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2747 g T a ec96553_3747_1_2045 Bool.false (nat_lit 7) (ec96553_3747_1_3661 g T a)

theorem ec96553_3747_1_3718 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5145136) ec96553_3747_1_796 (ec96553_3747_1_2605 g T) ec96553_3747_1_21 ec96553_3747_1_320 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_2615 g T ec96553_3747_1_21 (ec96553_3747_1_395 g T) ec96553_3747_1_320 (ec96553_3747_1_3669 g T)

theorem ec96553_3747_1_3719 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2616 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec96553_3747_1_468)) (Nat.mul (nat_lit 594) ec96553_3747_1_866) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_2619 g T ec96553_3747_1_468 ec96553_3747_1_866 (nat_lit 594) (ec96553_3747_1_3668 g T)

theorem ec96553_3747_1_3721 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2616 g T) ec96553_3747_1_89 ec96553_3747_1_1297 → @Eq.{1} Real ec96553_3747_1_89 ec96553_3747_1_468 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) (Nat.add ec96553_3747_1_866 ec96553_3747_1_1297) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_2625 g T ec96553_3747_1_468 ec96553_3747_1_89 ec96553_3747_1_866 ec96553_3747_1_1297 (ec96553_3747_1_3668 g T)

theorem ec96553_3747_1_3725 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real (ec96553_3747_1_713 g) (ec96553_3747_1_593 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) (Nat.add ec96553_3747_1_1437 ec96553_3747_1_1420) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3136 g T a (ec96553_3747_1_3170 g T a)

theorem ec96553_3747_1_3727 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) (Nat.add ec96553_3747_1_1437 ec96553_3747_1_1420) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3725 g T a (ec96553_3747_1_1957 g)

theorem ec96553_3747_1_3746 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real (ec96553_3747_1_642 g) (ec96553_3747_1_510 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) (Nat.add ec96553_3747_1_1256 ec96553_3747_1_1307) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_3219 g T (ec96553_3747_1_3090 g T)

theorem ec96553_3747_1_3747 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) (Nat.add ec96553_3747_1_1256 ec96553_3747_1_1307) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_3746 g T (ec96553_3747_1_1759 g)

theorem ec96553_3747_1_3748 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5145136) ec96553_3747_1_796 (ec96553_3747_1_2605 g T)) ec96553_3747_1_164 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_796 (nat_lit 1)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_2614 g T (nat_lit 1) ec96553_3747_1_164 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5145136)) (ec96553_3747_1_3718 g T)

theorem ec96553_3747_1_3749 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5145136) ec96553_3747_1_796 (ec96553_3747_1_2605 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec96553_3747_1_164) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_796 (nat_lit 1)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_2617 g T (nat_lit 1) ec96553_3747_1_164 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5145136)) (ec96553_3747_1_3718 g T)

theorem ec96553_3747_1_3751 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2616 g T) ec96553_3747_1_148 ec96553_3747_1_1069 → @LE.le.{0} Real Real.instLE ec96553_3747_1_485 ec96553_3747_1_148 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) (Nat.add ec96553_3747_1_902 ec96553_3747_1_1069) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_2624 g T ec96553_3747_1_485 ec96553_3747_1_148 ec96553_3747_1_902 ec96553_3747_1_1069 (ec96553_3747_1_3719 g T)

theorem ec96553_3747_1_3755 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real ec96553_3747_1_85 ec96553_3747_1_160 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) (Nat.add ec96553_3747_1_1472 ec96553_3747_1_1402) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3026 g T a (ec96553_3747_1_3312 g T a)

theorem ec96553_3747_1_3759 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) (Nat.add ec96553_3747_1_1472 ec96553_3747_1_1402) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3755 g T a ec96553_3747_1_210

theorem ec96553_3747_1_3771 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18782552352) ec96553_3747_1_894 (ec96553_3747_1_2748 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_462 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_894 ec96553_3747_1_582) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2752 g T a ec96553_3747_1_582 (ec96553_3747_1_462 g) (ec96553_3747_1_2435 g T a) (ec96553_3747_1_3703 g T a)

theorem ec96553_3747_1_3781 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) (Nat.mul (Nat.succ (nat_lit 2097151)) ec96553_3747_1_1963) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2696 g T a ec96553_3747_1_1963 Bool.false (nat_lit 2097151) (ec96553_3747_1_3727 g T a)

theorem ec96553_3747_1_3783 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) (Nat.mul (Nat.succ (nat_lit 127)) ec96553_3747_1_1871) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_2626 g T ec96553_3747_1_1871 Bool.false (nat_lit 127) (ec96553_3747_1_3747 g T)

theorem ec96553_3747_1_3785 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2616 g T) ec96553_3747_1_468 ec96553_3747_1_883 → @Eq.{1} Real ec96553_3747_1_468 ec96553_3747_1_164 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) (Nat.add ec96553_3747_1_806 ec96553_3747_1_883) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_2625 g T ec96553_3747_1_164 ec96553_3747_1_468 ec96553_3747_1_806 ec96553_3747_1_883 (ec96553_3747_1_3749 g T)

theorem ec96553_3747_1_3802 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) (Nat.mul (Nat.succ (nat_lit 2097151)) ec96553_3747_1_1972) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2696 g T a ec96553_3747_1_1972 Bool.false (nat_lit 2097151) (ec96553_3747_1_3759 g T a)

theorem ec96553_3747_1_3808 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec96553_3747_1_164 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) (Nat.add (nat_lit 0) ec96553_3747_1_818) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec96553_3747_1_2616 g T) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec96553_3747_1_164 (nat_lit 0) ec96553_3747_1_818 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec96553_3747_1_2616 g T)) (ec96553_3747_1_3748 g T)

theorem ec96553_3747_1_3809 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) (Nat.add (nat_lit 0) ec96553_3747_1_818) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_3808 g T OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

theorem ec96553_3747_1_3811 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2755 g T a) (ec96553_3747_1_91 g) ec96553_3747_1_1336 → @LE.le.{0} Real Real.instLE (ec96553_3747_1_462 g) (ec96553_3747_1_91 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) (Nat.add ec96553_3747_1_1349 ec96553_3747_1_1336) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2766 g T a (ec96553_3747_1_462 g) (ec96553_3747_1_91 g) ec96553_3747_1_1349 ec96553_3747_1_1336 (ec96553_3747_1_3771 g T a)

theorem ec96553_3747_1_3819 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) ec96553_3747_1_2004 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) (Nat.add ec96553_3747_1_1981 ec96553_3747_1_2004) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2714 g T a ec96553_3747_1_1981 ec96553_3747_1_2004 Bool.false Bool.false (ec96553_3747_1_3781 g T a)

theorem ec96553_3747_1_3821 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18782552352) ec96553_3747_1_894 (ec96553_3747_1_2748 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_91 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_894 ec96553_3747_1_546) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2752 g T a ec96553_3747_1_546 (ec96553_3747_1_91 g) (ec96553_3747_1_2417 g T a) (ec96553_3747_1_3769 g T a)

theorem ec96553_3747_1_3822 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18782552352) ec96553_3747_1_894 (ec96553_3747_1_2748 g T a)) (ec96553_3747_1_91 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_894 ec96553_3747_1_546) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2753 g T a ec96553_3747_1_546 (ec96553_3747_1_91 g) (ec96553_3747_1_2417 g T a) (ec96553_3747_1_3769 g T a)

theorem ec96553_3747_1_3823 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) ec96553_3747_1_2259 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) (Nat.add ec96553_3747_1_1880 ec96553_3747_1_2259) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_2623 g T ec96553_3747_1_1880 ec96553_3747_1_2259 Bool.false Bool.false (ec96553_3747_1_3783 g T)

theorem ec96553_3747_1_3827 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2773 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec96553_3747_1_89)) ec96553_3747_1_1448 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2776 g T a ec96553_3747_1_89 ec96553_3747_1_1448 (ec96553_3747_1_3777 g T a)

theorem ec96553_3747_1_3828 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2773 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec96553_3747_1_89) (Nat.mul (nat_lit 2) ec96553_3747_1_1448) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2779 g T a ec96553_3747_1_89 ec96553_3747_1_1448 (nat_lit 2) (ec96553_3747_1_3777 g T a)

theorem ec96553_3747_1_3829 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2773 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec96553_3747_1_89)) (Nat.mul (nat_lit 10) ec96553_3747_1_1463) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2780 g T a ec96553_3747_1_89 ec96553_3747_1_1463 (nat_lit 10) (ec96553_3747_1_3778 g T a)

theorem ec96553_3747_1_3843 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) (Nat.add ec96553_3747_1_1484 ec96553_3747_1_1453) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3841 g T a (ec96553_3747_1_1957 g)

theorem ec96553_3747_1_3845 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) (Nat.mul (Nat.succ (nat_lit 470981)) ec96553_3747_1_847) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_2626 g T ec96553_3747_1_847 Bool.true (nat_lit 470981) (ec96553_3747_1_3809 g T)

theorem ec96553_3747_1_3851 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) ec96553_3747_1_1937 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) (Nat.add ec96553_3747_1_1989 ec96553_3747_1_1937) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2714 g T a ec96553_3747_1_1989 ec96553_3747_1_1937 Bool.false Bool.false (ec96553_3747_1_3802 g T a)

theorem ec96553_3747_1_3861 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 75121819984) ec96553_3747_1_843 (ec96553_3747_1_2659 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_781 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_843 ec96553_3747_1_364) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2675 g T a ec96553_3747_1_364 (ec96553_3747_1_781 g T) (ec96553_3747_1_1644 g T a) (ec96553_3747_1_3831 g T a)

theorem ec96553_3747_1_3875 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2773 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec96553_3747_1_93) ec96553_3747_1_1166 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2773 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec96553_3747_1_162 ec96553_3747_1_93)) (Nat.add ec96553_3747_1_1476 ec96553_3747_1_1166) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2782 g T a ec96553_3747_1_162 ec96553_3747_1_93 ec96553_3747_1_1476 ec96553_3747_1_1166 (ec96553_3747_1_3829 g T a)

theorem ec96553_3747_1_3876 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2773 g T a) ec96553_3747_1_87 ec96553_3747_1_1516 → @Eq.{1} Real ec96553_3747_1_87 ec96553_3747_1_134 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) (Nat.add ec96553_3747_1_1448 ec96553_3747_1_1516) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2783 g T a ec96553_3747_1_134 ec96553_3747_1_87 ec96553_3747_1_1448 ec96553_3747_1_1516 (ec96553_3747_1_3827 g T a)

theorem ec96553_3747_1_3877 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) ec96553_3747_1_1907 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) (Nat.add ec96553_3747_1_886 ec96553_3747_1_1907) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_2623 g T ec96553_3747_1_886 ec96553_3747_1_1907 Bool.true Bool.false (ec96553_3747_1_3845 g T)

theorem ec96553_3747_1_3881 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) (Nat.mul (Nat.succ (nat_lit 262143)) ec96553_3747_1_2019) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2747 g T a ec96553_3747_1_2019 Bool.false (nat_lit 262143) (ec96553_3747_1_3843 g T a)

theorem ec96553_3747_1_3886 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2773 g T a) ec96553_3747_1_89 ec96553_3747_1_1448 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2773 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_3747_1_642 g) ec96553_3747_1_89) (Nat.add ec96553_3747_1_1443 ec96553_3747_1_1448) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2784 g T a (ec96553_3747_1_642 g) ec96553_3747_1_89 ec96553_3747_1_1443 ec96553_3747_1_1448 (ec96553_3747_1_3848 g T a)

theorem ec96553_3747_1_3896 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 75121819984) ec96553_3747_1_843 (ec96553_3747_1_2659 g T a) ec96553_3747_1_289 (ec96553_3747_1_1569 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2677 g T a ec96553_3747_1_289 (ec96553_3747_1_159 g T) (ec96553_3747_1_1569 g T a) (ec96553_3747_1_3857 g T a)

theorem ec96553_3747_1_3905 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2674 g T a) (ec96553_3747_1_803 g T a) ec96553_3747_1_1642 → @LE.le.{0} Real Real.instLE (ec96553_3747_1_781 g T) (ec96553_3747_1_803 g T a) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) (Nat.add ec96553_3747_1_1062 ec96553_3747_1_1642) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2698 g T a (ec96553_3747_1_781 g T) (ec96553_3747_1_803 g T a) ec96553_3747_1_1062 ec96553_3747_1_1642 (ec96553_3747_1_3861 g T a)

theorem ec96553_3747_1_3918 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2674 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_3747_1_83 g) ec96553_3747_1_85) (Nat.add ec96553_3747_1_1280 ec96553_3747_1_1480) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3529 g T a (ec96553_3747_1_2991 g T a)

theorem ec96553_3747_1_3920 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) ec96553_3747_1_1993 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) (Nat.add ec96553_3747_1_2031 ec96553_3747_1_1993) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2744 g T a ec96553_3747_1_2031 ec96553_3747_1_1993 Bool.false Bool.false (ec96553_3747_1_3881 g T a)

theorem ec96553_3747_1_3925 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18782552352) ec96553_3747_1_894 (ec96553_3747_1_2748 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_154 T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_894 ec96553_3747_1_513) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2752 g T a ec96553_3747_1_513 (ec96553_3747_1_154 T) (ec96553_3747_1_2383 g T a) (ec96553_3747_1_3878 g T a)

theorem ec96553_3747_1_3935 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 75121819984) ec96553_3747_1_843 (ec96553_3747_1_2659 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec96553_3747_1_468) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_843 ec96553_3747_1_232) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2675 g T a ec96553_3747_1_232 ec96553_3747_1_468 (ec96553_3747_1_1265 g T a) (ec96553_3747_1_3896 g T a)

theorem ec96553_3747_1_3936 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 75121819984) ec96553_3747_1_843 (ec96553_3747_1_2659 g T a)) ec96553_3747_1_468 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_843 ec96553_3747_1_232) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2682 g T a ec96553_3747_1_232 ec96553_3747_1_468 (ec96553_3747_1_1265 g T a) (ec96553_3747_1_3896 g T a)

theorem ec96553_3747_1_3939 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 75121819984) ec96553_3747_1_843 (ec96553_3747_1_2659 g T a) ec96553_3747_1_232 (ec96553_3747_1_1265 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2677 g T a ec96553_3747_1_232 ec96553_3747_1_468 (ec96553_3747_1_1265 g T a) (ec96553_3747_1_3896 g T a)

theorem ec96553_3747_1_3944 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2773 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_154 T)) ec96553_3747_1_1300 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2773 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_3747_1_1221 g) (ec96553_3747_1_154 T))) (Nat.add ec96553_3747_1_1417 ec96553_3747_1_1300) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2782 g T a (ec96553_3747_1_1221 g) (ec96553_3747_1_154 T) ec96553_3747_1_1417 ec96553_3747_1_1300 (ec96553_3747_1_3902 g T a)

theorem ec96553_3747_1_3961 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 75121819984) ec96553_3747_1_843 (ec96553_3747_1_2659 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_558 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_843 ec96553_3747_1_169) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2675 g T a ec96553_3747_1_169 (ec96553_3747_1_558 g T a) (ec96553_3747_1_714 g T) (ec96553_3747_1_3939 g T a)

theorem ec96553_3747_1_3962 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 75121819984) ec96553_3747_1_843 (ec96553_3747_1_2659 g T a) ec96553_3747_1_169 (ec96553_3747_1_714 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2677 g T a ec96553_3747_1_169 (ec96553_3747_1_558 g T a) (ec96553_3747_1_714 g T) (ec96553_3747_1_3939 g T a)

theorem ec96553_3747_1_3963 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 75121819984) ec96553_3747_1_843 (ec96553_3747_1_2659 g T a)) (ec96553_3747_1_558 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_843 ec96553_3747_1_169) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2682 g T a ec96553_3747_1_169 (ec96553_3747_1_558 g T a) (ec96553_3747_1_714 g T) (ec96553_3747_1_3939 g T a)

theorem ec96553_3747_1_3970 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2674 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec96553_3747_1_468) (Nat.mul (nat_lit 4) ec96553_3747_1_1002) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2713 g T a ec96553_3747_1_468 ec96553_3747_1_1002 (nat_lit 4) (ec96553_3747_1_3936 g T a)

theorem ec96553_3747_1_3974 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2672 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec96553_3747_1_468)) (Nat.mul (nat_lit 594) ec96553_3747_1_999) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2687 g T a ec96553_3747_1_468 ec96553_3747_1_999 (nat_lit 594) (ec96553_3747_1_3937 g T a)

theorem ec96553_3747_1_3978 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2674 g T a) ec96553_3747_1_89 ec96553_3747_1_1375 → @Eq.{1} Real ec96553_3747_1_89 ec96553_3747_1_468 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) (Nat.add ec96553_3747_1_1007 ec96553_3747_1_1375) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2707 g T a ec96553_3747_1_468 ec96553_3747_1_89 ec96553_3747_1_1007 ec96553_3747_1_1375 (ec96553_3747_1_3935 g T a)

theorem ec96553_3747_1_3989 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real ec96553_3747_1_85 ec96553_3747_1_160 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) (Nat.add ec96553_3747_1_1613 ec96553_3747_1_1474) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2786 g T a ec96553_3747_1_85 ec96553_3747_1_160 ec96553_3747_1_1613 ec96553_3747_1_1474 (ec96553_3747_1_2771 g T a ec96553_3747_1_932 ec96553_3747_1_85 (ec96553_3747_1_2749 g T a) (ec96553_3747_1_2774 g T a)) (ec96553_3747_1_3828 g T a)

theorem ec96553_3747_1_3990 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) (Nat.add ec96553_3747_1_1613 ec96553_3747_1_1474) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3989 g T a ec96553_3747_1_210

theorem ec96553_3747_1_4005 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 75121819984) ec96553_3747_1_843 (ec96553_3747_1_2659 g T a) ec96553_3747_1_103 (ec96553_3747_1_564 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2677 g T a ec96553_3747_1_103 ec96553_3747_1_226 (ec96553_3747_1_564 g T) (ec96553_3747_1_3962 g T a)

theorem ec96553_3747_1_4010 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 75121819984) ec96553_3747_1_843 (ec96553_3747_1_2659 g T a)) ec96553_3747_1_226 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_843 ec96553_3747_1_103) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2682 g T a ec96553_3747_1_103 ec96553_3747_1_226 (ec96553_3747_1_564 g T) (ec96553_3747_1_3962 g T a)

theorem ec96553_3747_1_4013 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2674 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec96553_3747_1_558 g T a))) (Nat.mul (nat_lit 65536) ec96553_3747_1_948) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2708 g T a (ec96553_3747_1_558 g T a) ec96553_3747_1_948 (nat_lit 65536) (ec96553_3747_1_3961 g T a)

theorem ec96553_3747_1_4017 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2672 g T a) ec96553_3747_1_148 ec96553_3747_1_1193 → @LE.le.{0} Real Real.instLE ec96553_3747_1_485 ec96553_3747_1_148 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) (Nat.add ec96553_3747_1_1023 ec96553_3747_1_1193) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2705 g T a ec96553_3747_1_485 ec96553_3747_1_148 ec96553_3747_1_1023 ec96553_3747_1_1193 (ec96553_3747_1_3974 g T a)

theorem ec96553_3747_1_4018 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2674 g T a) ec96553_3747_1_497 ec96553_3747_1_1033 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2674 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_3747_1_558 g T a) ec96553_3747_1_497) (Nat.add ec96553_3747_1_962 ec96553_3747_1_1033) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2684 g T a (ec96553_3747_1_558 g T a) ec96553_3747_1_497 ec96553_3747_1_962 ec96553_3747_1_1033 (ec96553_3747_1_3963 g T a)

theorem ec96553_3747_1_4034 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real (ec96553_3747_1_1363 g T) (ec96553_3747_1_947 g T) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) (Nat.add ec96553_3747_1_1487 ec96553_3747_1_1223) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2973 g T a (ec96553_3747_1_3680 g T a)

theorem ec96553_3747_1_4046 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 75121819984) ec96553_3747_1_843 (ec96553_3747_1_2659 g T a) ec96553_3747_1_6 (ec96553_3747_1_454 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2677 g T a ec96553_3747_1_6 ec96553_3747_1_164 (ec96553_3747_1_454 g T) (ec96553_3747_1_4005 g T a)

theorem ec96553_3747_1_4047 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 75121819984) ec96553_3747_1_843 (ec96553_3747_1_2659 g T a)) ec96553_3747_1_164 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_843 ec96553_3747_1_6) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2682 g T a ec96553_3747_1_6 ec96553_3747_1_164 (ec96553_3747_1_454 g T) (ec96553_3747_1_4005 g T a)

theorem ec96553_3747_1_4052 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) (Nat.mul (Nat.succ (nat_lit 63)) ec96553_3747_1_2087) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2781 g T a ec96553_3747_1_2087 Bool.false (nat_lit 63) (ec96553_3747_1_3990 g T a)

theorem ec96553_3747_1_4062 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2674 g T a) (ec96553_3747_1_629 g T a) ec96553_3747_1_1860 → @LT.lt.{0} Real Real.instLT (ec96553_3747_1_584 g T a) (ec96553_3747_1_629 g T a) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) (Nat.add ec96553_3747_1_993 ec96553_3747_1_1860) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2688 g T a (ec96553_3747_1_584 g T a) (ec96553_3747_1_629 g T a) ec96553_3747_1_993 ec96553_3747_1_1860 (ec96553_3747_1_4013 g T a)

theorem ec96553_3747_1_4065 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real (ec96553_3747_1_462 g) (ec96553_3747_1_163 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) (Nat.add ec96553_3747_1_1179 ec96553_3747_1_1245) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_3433 g T (ec96553_3747_1_3231 g T)

theorem ec96553_3747_1_4066 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) (Nat.add ec96553_3747_1_1179 ec96553_3747_1_1245) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_4065 g T (ec96553_3747_1_368 g)

theorem ec96553_3747_1_4081 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2755 g T a) (ec96553_3747_1_1191 g T a) ec96553_3747_1_1253 → @LT.lt.{0} Real Real.instLT (ec96553_3747_1_1331 g T) (ec96553_3747_1_1191 g T a) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) (Nat.add ec96553_3747_1_1246 ec96553_3747_1_1253) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2757 g T a (ec96553_3747_1_1331 g T) (ec96553_3747_1_1191 g T a) ec96553_3747_1_1246 ec96553_3747_1_1253 (ec96553_3747_1_4031 g T a)

theorem ec96553_3747_1_4082 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real (ec96553_3747_1_713 g) (ec96553_3747_1_593 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) (Nat.add ec96553_3747_1_1591 ec96553_3747_1_1498) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3122 g T a (ec96553_3747_1_3562 g T a)

theorem ec96553_3747_1_4083 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 75121819984) ec96553_3747_1_843 (ec96553_3747_1_2659 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_395 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_843 (nat_lit 1)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2675 g T a (nat_lit 1) (ec96553_3747_1_395 g T) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 75121819984)) (ec96553_3747_1_4046 g T a)

theorem ec96553_3747_1_4087 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 75121819984) ec96553_3747_1_843 (ec96553_3747_1_2659 g T a)) (ec96553_3747_1_395 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_843 (nat_lit 1)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2682 g T a (nat_lit 1) (ec96553_3747_1_395 g T) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 75121819984)) (ec96553_3747_1_4046 g T a)

theorem ec96553_3747_1_4089 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real ec96553_3747_1_226 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) (Nat.add (nat_lit 0) ec96553_3747_1_945) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2707 g T a OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec96553_3747_1_226 (nat_lit 0) ec96553_3747_1_945 (ec96553_3747_1_2704 g T a) (ec96553_3747_1_4010 g T a)

theorem ec96553_3747_1_4092 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) (Nat.add (nat_lit 0) ec96553_3747_1_945) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4089 g T a (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.true)

theorem ec96553_3747_1_4095 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2674 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec96553_3747_1_164) (Nat.mul (nat_lit 1048576) ec96553_3747_1_893) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2713 g T a ec96553_3747_1_164 ec96553_3747_1_893 (nat_lit 1048576) (ec96553_3747_1_4047 g T a)

theorem ec96553_3747_1_4101 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) (Nat.add ec96553_3747_1_1591 ec96553_3747_1_1498) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4082 g T a (ec96553_3747_1_1957 g)

theorem ec96553_3747_1_4104 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) (Nat.mul (Nat.succ (nat_lit 127)) ec96553_3747_1_1797) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_2626 g T ec96553_3747_1_1797 Bool.false (nat_lit 127) (ec96553_3747_1_4066 g T)

theorem ec96553_3747_1_4105 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) (Nat.add ec96553_3747_1_1960 ec96553_3747_1_1951) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_3288 g T (ec96553_3747_1_3411 g T)

theorem ec96553_3747_1_4108 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real (ec96553_3747_1_464 g) (ec96553_3747_1_155 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) (Nat.add ec96553_3747_1_1173 ec96553_3747_1_1201) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_3432 g T (ec96553_3747_1_3266 g T)

theorem ec96553_3747_1_4109 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) (Nat.add ec96553_3747_1_1173 ec96553_3747_1_1201) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_4108 g T (ec96553_3747_1_367 g)

theorem ec96553_3747_1_4116 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) (Nat.add ec96553_3747_1_1487 ec96553_3747_1_1223) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4034 g T a (ec96553_3747_1_2808 g T)

theorem ec96553_3747_1_4124 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec96553_3747_1_164 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) (Nat.add (nat_lit 0) ec96553_3747_1_893) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2688 g T a OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec96553_3747_1_164 (nat_lit 0) ec96553_3747_1_893 (ec96553_3747_1_2704 g T a) (ec96553_3747_1_4047 g T a)

theorem ec96553_3747_1_4127 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) (Nat.add (nat_lit 0) ec96553_3747_1_893) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4124 g T a OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

theorem ec96553_3747_1_4128 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) (Nat.mul (Nat.succ (nat_lit 2097151)) ec96553_3747_1_956) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2696 g T a ec96553_3747_1_956 Bool.false (nat_lit 2097151) (ec96553_3747_1_4092 g T a)

theorem ec96553_3747_1_4134 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2674 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_713 g)) ec96553_3747_1_1418 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2674 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_3747_1_395 g T) (ec96553_3747_1_713 g))) (Nat.add ec96553_3747_1_860 ec96553_3747_1_1418) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2706 g T a (ec96553_3747_1_395 g T) (ec96553_3747_1_713 g) ec96553_3747_1_860 ec96553_3747_1_1418 (ec96553_3747_1_4083 g T a)

theorem ec96553_3747_1_4143 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) (Nat.mul (Nat.succ (nat_lit 383)) ec96553_3747_1_1780) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_2626 g T ec96553_3747_1_1780 Bool.false (nat_lit 383) (ec96553_3747_1_4109 g T)

theorem ec96553_3747_1_4147 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) (Nat.mul (Nat.succ (nat_lit 63)) ec96553_3747_1_2080) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2781 g T a ec96553_3747_1_2080 Bool.false (nat_lit 63) (ec96553_3747_1_4101 g T a)

theorem ec96553_3747_1_4161 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2616 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec96553_3747_1_162 ec96553_3747_1_93)) (Nat.add ec96553_3747_1_1309 ec96553_3747_1_987) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_3204 g T (ec96553_3747_1_3550 g T)

theorem ec96553_3747_1_4165 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) (Nat.mul (Nat.succ (nat_lit 6847430647)) ec96553_3747_1_927) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2696 g T a ec96553_3747_1_927 Bool.true (nat_lit 6847430647) (ec96553_3747_1_4127 g T a)

theorem ec96553_3747_1_4170 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) ec96553_3747_1_1817 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) (Nat.add ec96553_3747_1_1804 ec96553_3747_1_1817) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_2623 g T ec96553_3747_1_1804 ec96553_3747_1_1817 Bool.false Bool.false (ec96553_3747_1_4143 g T)

theorem ec96553_3747_1_4180 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2773 g T a) (ec96553_3747_1_91 g) ec96553_3747_1_1359 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2773 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_3747_1_83 g) (ec96553_3747_1_91 g)) (Nat.add ec96553_3747_1_1333 ec96553_3747_1_1359) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2787 g T a (ec96553_3747_1_91 g) ec96553_3747_1_1333 ec96553_3747_1_1359 (ec96553_3747_1_4145 g T a)

theorem ec96553_3747_1_4181 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2773 g T a) ec96553_3747_1_85 ec96553_3747_1_1611 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2773 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_3747_1_83 g) ec96553_3747_1_85) (Nat.add ec96553_3747_1_1333 ec96553_3747_1_1611) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2787 g T a ec96553_3747_1_85 ec96553_3747_1_1333 ec96553_3747_1_1611 (ec96553_3747_1_4145 g T a)

theorem ec96553_3747_1_4182 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2616 g T) ec96553_3747_1_98 ec96553_3747_1_957 → @Eq.{1} Real ec96553_3747_1_98 ec96553_3747_1_299 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) (Nat.add ec96553_3747_1_1754 ec96553_3747_1_957) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_2625 g T ec96553_3747_1_299 ec96553_3747_1_98 ec96553_3747_1_1754 ec96553_3747_1_957 (ec96553_3747_1_4161 g T)

theorem ec96553_3747_1_4192 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) ec96553_3747_1_1016 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) (Nat.add ec96553_3747_1_981 ec96553_3747_1_1016) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2714 g T a ec96553_3747_1_981 ec96553_3747_1_1016 Bool.true Bool.false (ec96553_3747_1_4165 g T a)

theorem ec96553_3747_1_4208 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) (Nat.add ec96553_3747_1_2023 ec96553_3747_1_2048) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3672 g T a (ec96553_3747_1_3148 g T a)

theorem ec96553_3747_1_4212 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18782552352) ec96553_3747_1_894 (ec96553_3747_1_2748 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_1220 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_894 ec96553_3747_1_354) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2752 g T a ec96553_3747_1_354 (ec96553_3747_1_1220 g T a) (ec96553_3747_1_1762 g T a) (ec96553_3747_1_4178 g T a)

theorem ec96553_3747_1_4218 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real (ec96553_3747_1_510 g) (ec96553_3747_1_488 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) (Nat.add ec96553_3747_1_1494 ec96553_3747_1_1583) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3675 g T a (ec96553_3747_1_3159 g T a)

theorem ec96553_3747_1_4219 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) (Nat.add ec96553_3747_1_1494 ec96553_3747_1_1583) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4218 g T a (ec96553_3747_1_482 g)

theorem ec96553_3747_1_4221 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2773 g T a) (ec96553_3747_1_257 g) ec96553_3747_1_1916 → @Eq.{1} Real (ec96553_3747_1_358 g) (ec96553_3747_1_257 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) (Nat.add ec96553_3747_1_1317 ec96553_3747_1_1916) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2786 g T a (ec96553_3747_1_358 g) (ec96553_3747_1_257 g) ec96553_3747_1_1317 ec96553_3747_1_1916 (ec96553_3747_1_4183 g T a)

theorem ec96553_3747_1_4227 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real ec96553_3747_1_89 ec96553_3747_1_468 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) (Nat.add ec96553_3747_1_866 ec96553_3747_1_1297) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_3721 g T (ec96553_3747_1_3135 g T)

theorem ec96553_3747_1_4228 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) (Nat.add ec96553_3747_1_866 ec96553_3747_1_1297) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_4227 g T (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true)

theorem ec96553_3747_1_4236 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @LE.le.{0} Real Real.instLE (ec96553_3747_1_462 g) (ec96553_3747_1_91 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) (Nat.add ec96553_3747_1_1342 ec96553_3747_1_1314) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3436 g T a (ec96553_3747_1_3454 g T a)

theorem ec96553_3747_1_4247 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2755 g T a) (ec96553_3747_1_799 g T a) ec96553_3747_1_1664 → @LE.le.{0} Real Real.instLE (ec96553_3747_1_1220 g T a) (ec96553_3747_1_799 g T a) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) (Nat.add ec96553_3747_1_1126 ec96553_3747_1_1664) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2766 g T a (ec96553_3747_1_1220 g T a) (ec96553_3747_1_799 g T a) ec96553_3747_1_1126 ec96553_3747_1_1664 (ec96553_3747_1_4212 g T a)

theorem ec96553_3747_1_4248 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) (Nat.mul (Nat.succ (nat_lit 141695)) ec96553_3747_1_1691) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_2626 g T ec96553_3747_1_1691 Bool.false (nat_lit 141695) (ec96553_3747_1_4228 g T)

theorem ec96553_3747_1_4250 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) (Nat.mul (Nat.succ (nat_lit 63)) ec96553_3747_1_2072) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2781 g T a ec96553_3747_1_2072 Bool.false (nat_lit 63) (ec96553_3747_1_4219 g T a)

theorem ec96553_3747_1_4251 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) (Nat.add ec96553_3747_1_1935 ec96553_3747_1_1958) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_3523 g T (ec96553_3747_1_3374 g T)

theorem ec96553_3747_1_4256 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) (Nat.add ec96553_3747_1_1342 ec96553_3747_1_1314) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4236 g T a (ec96553_3747_1_2657 g)

theorem ec96553_3747_1_4262 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2773 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_3747_1_83 g) ec96553_3747_1_85) (Nat.add ec96553_3747_1_1333 ec96553_3747_1_1611) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4181 g T a (ec96553_3747_1_2775 g T a ec96553_3747_1_932 ec96553_3747_1_85 (ec96553_3747_1_2749 g T a) (ec96553_3747_1_2774 g T a))

theorem ec96553_3747_1_4268 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) ec96553_3747_1_1923 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) (Nat.add ec96553_3747_1_1709 ec96553_3747_1_1923) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_2623 g T ec96553_3747_1_1709 ec96553_3747_1_1923 Bool.false Bool.false (ec96553_3747_1_4248 g T)

theorem ec96553_3747_1_4270 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18782552352) ec96553_3747_1_894 (ec96553_3747_1_2748 g T a) ec96553_3747_1_248 (ec96553_3747_1_1334 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2754 g T a ec96553_3747_1_248 (ec96553_3747_1_159 g T) (ec96553_3747_1_1334 g T a) (ec96553_3747_1_4245 g T a)

theorem ec96553_3747_1_4276 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) ec96553_3747_1_2290 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) (Nat.add ec96553_3747_1_2279 ec96553_3747_1_2290) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_2623 g T ec96553_3747_1_2279 ec96553_3747_1_2290 Bool.false Bool.false (ec96553_3747_1_4251 g T)

theorem ec96553_3747_1_4278 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) (Nat.mul (Nat.succ (nat_lit 2097151)) ec96553_3747_1_1896) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2696 g T a ec96553_3747_1_1896 Bool.false (nat_lit 2097151) (ec96553_3747_1_4256 g T a)

theorem ec96553_3747_1_4281 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) ec96553_3747_1_2085 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) (Nat.add ec96553_3747_1_2079 ec96553_3747_1_2085) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2785 g T a ec96553_3747_1_2079 ec96553_3747_1_2085 Bool.false Bool.false (ec96553_3747_1_4250 g T a)

theorem ec96553_3747_1_4292 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2773 g T a) (ec96553_3747_1_686 g) ec96553_3747_1_1985 → @Eq.{1} Real (ec96553_3747_1_924 g) (ec96553_3747_1_686 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) (Nat.add ec96553_3747_1_1275 ec96553_3747_1_1985) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2786 g T a (ec96553_3747_1_924 g) (ec96553_3747_1_686 g) ec96553_3747_1_1275 ec96553_3747_1_1985 (ec96553_3747_1_4258 g T a)

theorem ec96553_3747_1_4303 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18782552352) ec96553_3747_1_894 (ec96553_3747_1_2748 g T a)) ec96553_3747_1_468 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_894 ec96553_3747_1_194) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2753 g T a ec96553_3747_1_194 ec96553_3747_1_468 (ec96553_3747_1_908 g T a) (ec96553_3747_1_4270 g T a)

theorem ec96553_3747_1_4304 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18782552352) ec96553_3747_1_894 (ec96553_3747_1_2748 g T a) ec96553_3747_1_194 (ec96553_3747_1_908 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2754 g T a ec96553_3747_1_194 ec96553_3747_1_468 (ec96553_3747_1_908 g T a) (ec96553_3747_1_4270 g T a)

theorem ec96553_3747_1_4306 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2674 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_3747_1_541 g T a) ec96553_3747_1_217) (Nat.add ec96553_3747_1_1500 ec96553_3747_1_938) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2912 g T a (ec96553_3747_1_4095 g T a)

theorem ec96553_3747_1_4317 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real (ec96553_3747_1_559 g) (ec96553_3747_1_246 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) (Nat.add ec96553_3747_1_1450 ec96553_3747_1_1941) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3083 g T a (ec96553_3747_1_3918 g T a)

theorem ec96553_3747_1_4326 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) (Nat.add ec96553_3747_1_1530 ec96553_3747_1_1197) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4277 g T a (ec96553_3747_1_2808 g T)

theorem ec96553_3747_1_4328 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18782552352) ec96553_3747_1_894 (ec96553_3747_1_2748 g T a)) (ec96553_3747_1_558 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_894 ec96553_3747_1_104) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2753 g T a ec96553_3747_1_104 (ec96553_3747_1_558 g T a) ec96553_3747_1_501 (ec96553_3747_1_4304 g T a)

theorem ec96553_3747_1_4329 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18782552352) ec96553_3747_1_894 (ec96553_3747_1_2748 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_558 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_894 ec96553_3747_1_104) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2752 g T a ec96553_3747_1_104 (ec96553_3747_1_558 g T a) ec96553_3747_1_501 (ec96553_3747_1_4304 g T a)

theorem ec96553_3747_1_4330 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18782552352) ec96553_3747_1_894 (ec96553_3747_1_2748 g T a) ec96553_3747_1_104 ec96553_3747_1_501 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2754 g T a ec96553_3747_1_104 (ec96553_3747_1_558 g T a) ec96553_3747_1_501 (ec96553_3747_1_4304 g T a)

theorem ec96553_3747_1_4332 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2674 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_3747_1_91 g) (ec96553_3747_1_154 T))) (Nat.add ec96553_3747_1_1316 ec96553_3747_1_1261) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3485 g T a (ec96553_3747_1_3542 g T a)

theorem ec96553_3747_1_4335 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2755 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec96553_3747_1_468) (Nat.mul (nat_lit 3) ec96553_3747_1_1049) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2767 g T a ec96553_3747_1_468 ec96553_3747_1_1049 (nat_lit 3) (ec96553_3747_1_4303 g T a)

theorem ec96553_3747_1_4347 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) (Nat.add ec96553_3747_1_1450 ec96553_3747_1_1941) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4317 g T a (ec96553_3747_1_2664 g)

theorem ec96553_3747_1_4353 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) (Nat.mul (Nat.succ (nat_lit 1)) ec96553_3747_1_1950) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2747 g T a ec96553_3747_1_1950 Bool.false (nat_lit 1) (ec96553_3747_1_4326 g T a)

theorem ec96553_3747_1_4354 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2773 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec96553_3747_1_84)) (Nat.mul (nat_lit 10) ec96553_3747_1_1211) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2780 g T a ec96553_3747_1_84 ec96553_3747_1_1211 (nat_lit 10) (ec96553_3747_1_4323 g T a)

theorem ec96553_3747_1_4355 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2773 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec96553_3747_1_84) (Nat.mul (nat_lit 256) ec96553_3747_1_1205) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2779 g T a ec96553_3747_1_84 ec96553_3747_1_1205 (nat_lit 256) (ec96553_3747_1_4324 g T a)

theorem ec96553_3747_1_4357 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2674 g T a) (ec96553_3747_1_395 g T) ec96553_3747_1_878 → @Eq.{1} Real (ec96553_3747_1_395 g T) (ec96553_3747_1_294 g T) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) (Nat.add ec96553_3747_1_1864 ec96553_3747_1_878) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2707 g T a (ec96553_3747_1_294 g T) (ec96553_3747_1_395 g T) ec96553_3747_1_1864 ec96553_3747_1_878 (ec96553_3747_1_4332 g T a)

theorem ec96553_3747_1_4359 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18782552352) ec96553_3747_1_894 (ec96553_3747_1_2748 g T a)) ec96553_3747_1_226 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_894 ec96553_3747_1_47) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2753 g T a ec96553_3747_1_47 ec96553_3747_1_226 ec96553_3747_1_317 (ec96553_3747_1_4330 g T a)

theorem ec96553_3747_1_4360 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18782552352) ec96553_3747_1_894 (ec96553_3747_1_2748 g T a) ec96553_3747_1_47 ec96553_3747_1_317 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2754 g T a ec96553_3747_1_47 ec96553_3747_1_226 ec96553_3747_1_317 (ec96553_3747_1_4330 g T a)

theorem ec96553_3747_1_4365 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2755 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec96553_3747_1_558 g T a))) (Nat.mul (nat_lit 65536) ec96553_3747_1_1006) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2760 g T a (ec96553_3747_1_558 g T a) ec96553_3747_1_1006 (nat_lit 65536) (ec96553_3747_1_4329 g T a)

theorem ec96553_3747_1_4366 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2755 g T a) ec96553_3747_1_489 ec96553_3747_1_1055 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2755 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_3747_1_558 g T a) ec96553_3747_1_489) (Nat.add ec96553_3747_1_1009 ec96553_3747_1_1055) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2762 g T a (ec96553_3747_1_558 g T a) ec96553_3747_1_489 ec96553_3747_1_1009 ec96553_3747_1_1055 (ec96553_3747_1_4328 g T a)

theorem ec96553_3747_1_4370 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2773 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_3747_1_713 g) ec96553_3747_1_87)) (Nat.add ec96553_3747_1_1499 ec96553_3747_1_1523) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3607 g T a (ec96553_3747_1_3482 g T a)

theorem ec96553_3747_1_4374 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) (Nat.mul (Nat.succ (nat_lit 2097151)) ec96553_3747_1_2200) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2696 g T a ec96553_3747_1_2200 Bool.false (nat_lit 2097151) (ec96553_3747_1_4347 g T a)

theorem ec96553_3747_1_4383 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18782552352) ec96553_3747_1_894 (ec96553_3747_1_2748 g T a)) ec96553_3747_1_164 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_894 (nat_lit 1)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2753 g T a (nat_lit 1) ec96553_3747_1_164 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 18782552352)) (ec96553_3747_1_4360 g T a)

theorem ec96553_3747_1_4384 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2773 g T a) ec96553_3747_1_93 ec96553_3747_1_1184 → @Eq.{1} Real ec96553_3747_1_93 ec96553_3747_1_142 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) (Nat.add ec96553_3747_1_1226 ec96553_3747_1_1184) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2783 g T a ec96553_3747_1_142 ec96553_3747_1_93 ec96553_3747_1_1226 ec96553_3747_1_1184 (ec96553_3747_1_4354 g T a)

theorem ec96553_3747_1_4385 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) ec96553_3747_1_2064 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) (Nat.add ec96553_3747_1_1956 ec96553_3747_1_2064) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2744 g T a ec96553_3747_1_1956 ec96553_3747_1_2064 Bool.false Bool.false (ec96553_3747_1_4353 g T a)

theorem ec96553_3747_1_4393 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2755 g T a) (ec96553_3747_1_629 g T a) ec96553_3747_1_1920 → @LT.lt.{0} Real Real.instLT (ec96553_3747_1_584 g T a) (ec96553_3747_1_629 g T a) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) (Nat.add ec96553_3747_1_1032 ec96553_3747_1_1920) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2757 g T a (ec96553_3747_1_584 g T a) (ec96553_3747_1_629 g T a) ec96553_3747_1_1032 ec96553_3747_1_1920 (ec96553_3747_1_4365 g T a)

theorem ec96553_3747_1_4404 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2773 g T a) (ec96553_3747_1_1113 g) ec96553_3747_1_1466 → @Eq.{1} Real (ec96553_3747_1_1113 g) (ec96553_3747_1_766 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) (Nat.add ec96553_3747_1_2055 ec96553_3747_1_1466) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2783 g T a (ec96553_3747_1_766 g) (ec96553_3747_1_1113 g) ec96553_3747_1_2055 ec96553_3747_1_1466 (ec96553_3747_1_4370 g T a)

theorem ec96553_3747_1_4406 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) ec96553_3747_1_2314 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) (Nat.add ec96553_3747_1_2207 ec96553_3747_1_2314) (Bool.or Bool.false Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2714 g T a ec96553_3747_1_2207 ec96553_3747_1_2314 Bool.false Bool.true (ec96553_3747_1_4374 g T a)

theorem ec96553_3747_1_4411 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real ec96553_3747_1_226 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) (Nat.add (nat_lit 0) ec96553_3747_1_950) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2764 g T a OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec96553_3747_1_226 (nat_lit 0) ec96553_3747_1_950 (ec96553_3747_1_2759 g T a) (ec96553_3747_1_4359 g T a)

theorem ec96553_3747_1_4412 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) (Nat.add (nat_lit 0) ec96553_3747_1_950) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4411 g T a (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.true)

theorem ec96553_3747_1_4413 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2755 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec96553_3747_1_164) (Nat.mul (nat_lit 1048576) ec96553_3747_1_921) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2767 g T a ec96553_3747_1_164 ec96553_3747_1_921 (nat_lit 1048576) (ec96553_3747_1_4383 g T a)

theorem ec96553_3747_1_4417 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2773 g T a) ec96553_3747_1_638 ec96553_3747_1_1056 → @Eq.{1} Real ec96553_3747_1_638 ec96553_3747_1_98 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) (Nat.add ec96553_3747_1_1160 ec96553_3747_1_1056) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2783 g T a ec96553_3747_1_98 ec96553_3747_1_638 ec96553_3747_1_1160 ec96553_3747_1_1056 (ec96553_3747_1_4390 g T a)

theorem ec96553_3747_1_4424 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec96553_3747_1_164 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) (Nat.add (nat_lit 0) ec96553_3747_1_921) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2757 g T a OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec96553_3747_1_164 (nat_lit 0) ec96553_3747_1_921 (ec96553_3747_1_2759 g T a) (ec96553_3747_1_4383 g T a)

theorem ec96553_3747_1_4425 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) (Nat.add (nat_lit 0) ec96553_3747_1_921) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4424 g T a OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

theorem ec96553_3747_1_4426 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) (Nat.mul (Nat.succ (nat_lit 524287)) ec96553_3747_1_982) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2763 g T a ec96553_3747_1_982 Bool.false (nat_lit 524287) (ec96553_3747_1_4412 g T a)

theorem ec96553_3747_1_4427 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real (ec96553_3747_1_559 g) (ec96553_3747_1_246 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) (Nat.add ec96553_3747_1_1603 ec96553_3747_1_2054) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2895 g T a (ec96553_3747_1_4262 g T a)

theorem ec96553_3747_1_4437 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) (Nat.add ec96553_3747_1_1603 ec96553_3747_1_2054) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4427 g T a (ec96553_3747_1_2664 g)

theorem ec96553_3747_1_4439 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) (Nat.mul (Nat.succ (nat_lit 1711857655)) ec96553_3747_1_963) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2763 g T a ec96553_3747_1_963 Bool.true (nat_lit 1711857655) (ec96553_3747_1_4425 g T a)

theorem ec96553_3747_1_4442 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real ec96553_3747_1_89 ec96553_3747_1_468 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) (Nat.add ec96553_3747_1_1007 ec96553_3747_1_1375) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3978 g T a (ec96553_3747_1_3274 g T a)

theorem ec96553_3747_1_4447 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) (Nat.add ec96553_3747_1_1007 ec96553_3747_1_1375) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4442 g T a (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true)

theorem ec96553_3747_1_4458 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LE.le.{0} Real Real.instLE ec96553_3747_1_485 ec96553_3747_1_148 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) (Nat.add ec96553_3747_1_902 ec96553_3747_1_1069) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_3751 g T (ec96553_3747_1_3538 g T)

theorem ec96553_3747_1_4459 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) (Nat.add ec96553_3747_1_902 ec96553_3747_1_1069) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_4458 g T ec96553_3747_1_344

theorem ec96553_3747_1_4460 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2755 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_3747_1_1113 g) (ec96553_3747_1_91 g))) (Nat.add ec96553_3747_1_1457 ec96553_3747_1_1343) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3484 g T a (ec96553_3747_1_3821 g T a)

theorem ec96553_3747_1_4462 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) (Nat.mul (Nat.succ (nat_lit 63)) ec96553_3747_1_2264) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2781 g T a ec96553_3747_1_2264 Bool.false (nat_lit 63) (ec96553_3747_1_4437 g T a)

theorem ec96553_3747_1_4463 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) ec96553_3747_1_1053 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) (Nat.add ec96553_3747_1_1017 ec96553_3747_1_1053) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2761 g T a ec96553_3747_1_1017 ec96553_3747_1_1053 Bool.true Bool.false (ec96553_3747_1_4439 g T a)

theorem ec96553_3747_1_4465 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2674 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_3747_1_395 g T) (ec96553_3747_1_713 g))) (Nat.add ec96553_3747_1_860 ec96553_3747_1_1418) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4134 g T a (ec96553_3747_1_3165 g T a)

theorem ec96553_3747_1_4469 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) (Nat.mul (Nat.succ (nat_lit 2071986175)) ec96553_3747_1_1788) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2696 g T a ec96553_3747_1_1788 Bool.false (nat_lit 2071986175) (ec96553_3747_1_4447 g T a)

theorem ec96553_3747_1_4472 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) (Nat.mul (Nat.succ (nat_lit 554)) ec96553_3747_1_1628) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_2626 g T ec96553_3747_1_1628 Bool.false (nat_lit 554) (ec96553_3747_1_4459 g T)

theorem ec96553_3747_1_4479 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2773 g T a) (ec96553_3747_1_83 g) ec96553_3747_1_1333 → @LE.le.{0} Real Real.instLE ec96553_3747_1_638 (ec96553_3747_1_83 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) (Nat.add ec96553_3747_1_1076 ec96553_3747_1_1333) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2777 g T a ec96553_3747_1_638 (ec96553_3747_1_83 g) ec96553_3747_1_1076 ec96553_3747_1_1333 (ec96553_3747_1_4450 g T a)

theorem ec96553_3747_1_4482 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) (Nat.add ec96553_3747_1_1506 ec96553_3747_1_1953) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4471 g T a (ec96553_3747_1_2664 g)

theorem ec96553_3747_1_4483 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real ec96553_3747_1_87 ec96553_3747_1_134 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) (Nat.add ec96553_3747_1_1448 ec96553_3747_1_1516) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3876 g T a (ec96553_3747_1_3483 g T a)

theorem ec96553_3747_1_4484 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) (Nat.add ec96553_3747_1_1448 ec96553_3747_1_1516) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4483 g T a ec96553_3747_1_54

theorem ec96553_3747_1_4487 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2674 g T a) (ec96553_3747_1_979 g T) ec96553_3747_1_1539 → @Eq.{1} Real (ec96553_3747_1_979 g T) (ec96553_3747_1_916 g T) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) (Nat.add ec96553_3747_1_1772 ec96553_3747_1_1539) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2707 g T a (ec96553_3747_1_916 g T) (ec96553_3747_1_979 g T) ec96553_3747_1_1772 ec96553_3747_1_1539 (ec96553_3747_1_4465 g T a)

theorem ec96553_3747_1_4488 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2755 g T a) (ec96553_3747_1_1221 g) ec96553_3747_1_1395 → @Eq.{1} Real (ec96553_3747_1_1221 g) (ec96553_3747_1_1170 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) (Nat.add ec96553_3747_1_1949 ec96553_3747_1_1395) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2764 g T a (ec96553_3747_1_1170 g) (ec96553_3747_1_1221 g) ec96553_3747_1_1949 ec96553_3747_1_1395 (ec96553_3747_1_4460 g T a)

theorem ec96553_3747_1_4494 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) ec96553_3747_1_2304 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) (Nat.add ec96553_3747_1_1816 ec96553_3747_1_2304) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2714 g T a ec96553_3747_1_1816 ec96553_3747_1_2304 Bool.false Bool.false (ec96553_3747_1_4469 g T a)

theorem ec96553_3747_1_4495 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) ec96553_3747_1_2106 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) (Nat.add ec96553_3747_1_1645 ec96553_3747_1_2106) (Bool.or Bool.false Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_2623 g T ec96553_3747_1_1645 ec96553_3747_1_2106 Bool.false Bool.true (ec96553_3747_1_4472 g T)

theorem ec96553_3747_1_4499 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2773 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec96553_3747_1_468)) (Nat.mul (nat_lit 594) ec96553_3747_1_1048) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2780 g T a ec96553_3747_1_468 ec96553_3747_1_1048 (nat_lit 594) (ec96553_3747_1_4473 g T a)

theorem ec96553_3747_1_4507 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) (Nat.mul (Nat.succ (nat_lit 262143)) ec96553_3747_1_2217) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2747 g T a ec96553_3747_1_2217 Bool.false (nat_lit 262143) (ec96553_3747_1_4482 g T a)

theorem ec96553_3747_1_4508 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) (Nat.mul (Nat.succ (nat_lit 63)) ec96553_3747_1_2035) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2781 g T a ec96553_3747_1_2035 Bool.false (nat_lit 63) (ec96553_3747_1_4484 g T a)

theorem ec96553_3747_1_4509 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) (Nat.add ec96553_3747_1_2006 ec96553_3747_1_1426) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4480 g T a (ec96553_3747_1_2809 g)

theorem ec96553_3747_1_4512 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2773 g T a) ec96553_3747_1_148 ec96553_3747_1_1225 → @LE.le.{0} Real Real.instLE ec96553_3747_1_485 ec96553_3747_1_148 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) (Nat.add ec96553_3747_1_1054 ec96553_3747_1_1225) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2777 g T a ec96553_3747_1_485 ec96553_3747_1_148 ec96553_3747_1_1054 ec96553_3747_1_1225 (ec96553_3747_1_4499 g T a)

theorem ec96553_3747_1_4517 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2755 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_3747_1_541 g T a) ec96553_3747_1_217) (Nat.add ec96553_3747_1_1580 ec96553_3747_1_955) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2885 g T a (ec96553_3747_1_4413 g T a)

theorem ec96553_3747_1_4519 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) ec96553_3747_1_1886 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) (Nat.add ec96553_3747_1_2224 ec96553_3747_1_1886) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2744 g T a ec96553_3747_1_2224 ec96553_3747_1_1886 Bool.false Bool.false (ec96553_3747_1_4507 g T a)

theorem ec96553_3747_1_4520 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real ec96553_3747_1_468 ec96553_3747_1_164 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) (Nat.add ec96553_3747_1_806 ec96553_3747_1_883) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_3785 g T (ec96553_3747_1_3670 g T)

theorem ec96553_3747_1_4522 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) (Nat.add ec96553_3747_1_806 ec96553_3747_1_883) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_4520 g T ec96553_3747_1_586

theorem ec96553_3747_1_4523 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) ec96553_3747_1_2121 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) (Nat.add ec96553_3747_1_2042 ec96553_3747_1_2121) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2785 g T a ec96553_3747_1_2042 ec96553_3747_1_2121 Bool.false Bool.false (ec96553_3747_1_4508 g T a)

theorem ec96553_3747_1_4524 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) (Nat.mul (Nat.succ (nat_lit 262143)) ec96553_3747_1_2220) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2747 g T a ec96553_3747_1_2220 Bool.false (nat_lit 262143) (ec96553_3747_1_4509 g T a)

theorem ec96553_3747_1_4526 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real (ec96553_3747_1_979 g T) (ec96553_3747_1_916 g T) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) (Nat.add ec96553_3747_1_1772 ec96553_3747_1_1539) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4487 g T a (ec96553_3747_1_2682 g T a ec96553_3747_1_810 (ec96553_3747_1_979 g T) (ec96553_3747_1_2644 g T a) (ec96553_3747_1_2673 g T a))

theorem ec96553_3747_1_4534 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) (Nat.add ec96553_3747_1_886 ec96553_3747_1_1907) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_3877 g T (ec96553_3747_1_3606 g T)

theorem ec96553_3747_1_4535 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) (Nat.mul (Nat.succ (nat_lit 470981)) ec96553_3747_1_1554) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_2626 g T ec96553_3747_1_1554 Bool.false (nat_lit 470981) (ec96553_3747_1_4522 g T)

theorem ec96553_3747_1_4538 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) (Nat.add ec96553_3747_1_1981 ec96553_3747_1_2004) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3819 g T a (ec96553_3747_1_3677 g T a)

theorem ec96553_3747_1_4554 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) (Nat.add ec96553_3747_1_2039 ec96553_3747_1_1452) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4518 g T a (ec96553_3747_1_2809 g)

theorem ec96553_3747_1_4555 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) ec96553_3747_1_2253 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) (Nat.add ec96553_3747_1_1578 ec96553_3747_1_2253) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_2623 g T ec96553_3747_1_1578 ec96553_3747_1_2253 Bool.false Bool.false (ec96553_3747_1_4535 g T)

theorem ec96553_3747_1_4556 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) (Nat.add ec96553_3747_1_1305 ec96553_3747_1_1299) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4547 g T a (ec96553_3747_1_2657 g)

theorem ec96553_3747_1_4563 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) (Nat.mul (Nat.succ (nat_lit 524287)) ec96553_3747_1_2240) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2763 g T a ec96553_3747_1_2240 Bool.false (nat_lit 524287) (ec96553_3747_1_4554 g T a)

theorem ec96553_3747_1_4565 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) (Nat.add ec96553_3747_1_1772 ec96553_3747_1_1539) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (a : Bool) ↦ ec96553_3747_1_4526 g T a (ec96553_3747_1_2819 g T hT)

theorem ec96553_3747_1_4567 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) (Nat.add ec96553_3747_1_2128 ec96553_3747_1_2092) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3522 g T a (ec96553_3747_1_4052 g T a)

theorem ec96553_3747_1_4568 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) (Nat.mul (Nat.succ (nat_lit 262143)) ec96553_3747_1_1876) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2747 g T a ec96553_3747_1_1876 Bool.false (nat_lit 262143) (ec96553_3747_1_4556 g T a)

theorem ec96553_3747_1_4582 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2755 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_3747_1_1221 g) (ec96553_3747_1_154 T))) (Nat.add ec96553_3747_1_1396 ec96553_3747_1_1284) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3683 g T a (ec96553_3747_1_3925 g T a)

theorem ec96553_3747_1_4583 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @LE.le.{0} Real Real.instLE (ec96553_3747_1_462 g) (ec96553_3747_1_91 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) (Nat.add ec96553_3747_1_1349 ec96553_3747_1_1336) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3811 g T a (ec96553_3747_1_3822 g T a)

theorem ec96553_3747_1_4584 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) (Nat.mul (Nat.succ (nat_lit 2097151)) ec96553_3747_1_2167) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (a : Bool) ↦ ec96553_3747_1_2696 g T a ec96553_3747_1_2167 Bool.false (nat_lit 2097151) (ec96553_3747_1_4565 g T hT a)

theorem ec96553_3747_1_4588 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) ec96553_3747_1_1861 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) (Nat.add ec96553_3747_1_2244 ec96553_3747_1_1861) (Bool.or Bool.false Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2761 g T a ec96553_3747_1_2244 ec96553_3747_1_1861 Bool.false Bool.true (ec96553_3747_1_4563 g T a)

theorem ec96553_3747_1_4595 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) ec96553_3747_1_2307 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) (Nat.add ec96553_3747_1_2356 ec96553_3747_1_2307) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2785 g T a ec96553_3747_1_2356 ec96553_3747_1_2307 Bool.false Bool.false (ec96553_3747_1_4567 g T a)

theorem ec96553_3747_1_4601 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2773 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_3747_1_642 g) ec96553_3747_1_89) (Nat.add ec96553_3747_1_1443 ec96553_3747_1_1448) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3886 g T a (ec96553_3747_1_3777 g T a)

theorem ec96553_3747_1_4602 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) (Nat.add ec96553_3747_1_1349 ec96553_3747_1_1336) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4583 g T a (ec96553_3747_1_2657 g)

theorem ec96553_3747_1_4604 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2755 g T a) (ec96553_3747_1_1365 g T) ec96553_3747_1_1376 → @Eq.{1} Real (ec96553_3747_1_1365 g T) (ec96553_3747_1_1322 g T) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) (Nat.add ec96553_3747_1_1921 ec96553_3747_1_1376) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2764 g T a (ec96553_3747_1_1322 g T) (ec96553_3747_1_1365 g T) ec96553_3747_1_1921 ec96553_3747_1_1376 (ec96553_3747_1_4582 g T a)

theorem ec96553_3747_1_4606 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) ec96553_3747_1_2094 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) (Nat.add ec96553_3747_1_2175 ec96553_3747_1_2094) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (a : Bool) ↦ ec96553_3747_1_2714 g T a ec96553_3747_1_2175 ec96553_3747_1_2094 Bool.false Bool.false (ec96553_3747_1_4584 g T hT a)

theorem ec96553_3747_1_4611 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) (Nat.mul (Nat.succ (nat_lit 524287)) ec96553_3747_1_1918) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2763 g T a ec96553_3747_1_1918 Bool.false (nat_lit 524287) (ec96553_3747_1_4602 g T a)

theorem ec96553_3747_1_4629 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real ec96553_3747_1_98 ec96553_3747_1_299 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) (Nat.add ec96553_3747_1_1754 ec96553_3747_1_957) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_4182 g T (ec96553_3747_1_3581 g T)

theorem ec96553_3747_1_4630 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) (Nat.add ec96553_3747_1_1754 ec96553_3747_1_957) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_4629 g T ec96553_3747_1_338

theorem ec96553_3747_1_4639 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) (Nat.mul (Nat.succ (nat_lit 14207)) ec96553_3747_1_2065) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_2626 g T ec96553_3747_1_2065 Bool.false (nat_lit 14207) (ec96553_3747_1_4630 g T)

theorem ec96553_3747_1_4650 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) (Nat.add ec96553_3747_1_1709 ec96553_3747_1_1923) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_4268 g T (ec96553_3747_1_3588 g T)

theorem ec96553_3747_1_4659 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) (Nat.add ec96553_3747_1_1989 ec96553_3747_1_1937) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3851 g T a (ec96553_3747_1_4116 g T a)

theorem ec96553_3747_1_4669 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2674 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_3747_1_558 g T a) ec96553_3747_1_497) (Nat.add ec96553_3747_1_962 ec96553_3747_1_1033) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4018 g T a (ec96553_3747_1_3970 g T a)

theorem ec96553_3747_1_4671 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) ec96553_3747_1_2321 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) (Nat.add ec96553_3747_1_2292 ec96553_3747_1_2321) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2714 g T a ec96553_3747_1_2292 ec96553_3747_1_2321 Bool.false Bool.false (ec96553_3747_1_4659 g T a)

theorem ec96553_3747_1_4684 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @LT.lt.{0} Real Real.instLT (ec96553_3747_1_1331 g T) (ec96553_3747_1_1191 g T a) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) (Nat.add ec96553_3747_1_1246 ec96553_3747_1_1253) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4081 g T a (ec96553_3747_1_3986 g T a)

theorem ec96553_3747_1_4688 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) (Nat.add ec96553_3747_1_1021 ec96553_3747_1_1266) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4682 g T a (ec96553_3747_1_2651 g)

theorem ec96553_3747_1_4689 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) (Nat.add ec96553_3747_1_2031 ec96553_3747_1_1993) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3920 g T a (ec96553_3747_1_4171 g T a)

theorem ec96553_3747_1_4699 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) (Nat.mul (Nat.succ (nat_lit 25952255)) ec96553_3747_1_1741) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2747 g T a ec96553_3747_1_1741 Bool.false (nat_lit 25952255) (ec96553_3747_1_4688 g T a)

theorem ec96553_3747_1_4705 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) ec96553_3747_1_1707 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) (Nat.add ec96553_3747_1_1760 ec96553_3747_1_1707) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2744 g T a ec96553_3747_1_1760 ec96553_3747_1_1707 Bool.false Bool.false (ec96553_3747_1_4699 g T a)

theorem ec96553_3747_1_4708 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2773 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_3747_1_1221 g) (ec96553_3747_1_154 T))) (Nat.add ec96553_3747_1_1417 ec96553_3747_1_1300) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3944 g T a (ec96553_3747_1_4224 g T a)

theorem ec96553_3747_1_4711 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) (Nat.add ec96553_3747_1_1956 ec96553_3747_1_2064) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4385 g T a (ec96553_3747_1_3714 g T a)

theorem ec96553_3747_1_4715 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real (ec96553_3747_1_1113 g) (ec96553_3747_1_766 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) (Nat.add ec96553_3747_1_2055 ec96553_3747_1_1466) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4404 g T a (ec96553_3747_1_3707 g T a)

theorem ec96553_3747_1_4722 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2773 g T a) (ec96553_3747_1_1365 g T) ec96553_3747_1_1410 → @Eq.{1} Real (ec96553_3747_1_1365 g T) (ec96553_3747_1_1322 g T) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) (Nat.add ec96553_3747_1_1927 ec96553_3747_1_1410) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2783 g T a (ec96553_3747_1_1322 g T) (ec96553_3747_1_1365 g T) ec96553_3747_1_1927 ec96553_3747_1_1410 (ec96553_3747_1_4708 g T a)

theorem ec96553_3747_1_4723 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2773 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_3747_1_83 g) (ec96553_3747_1_91 g)) (Nat.add ec96553_3747_1_1333 ec96553_3747_1_1359) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4180 g T a (ec96553_3747_1_4074 g T a)

theorem ec96553_3747_1_4724 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) (Nat.add ec96553_3747_1_1804 ec96553_3747_1_1817) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_4170 g T (ec96553_3747_1_4104 g T)

theorem ec96553_3747_1_4736 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) (Nat.add ec96553_3747_1_2055 ec96553_3747_1_1466) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4715 g T a (ec96553_3747_1_2809 g)

theorem ec96553_3747_1_4745 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2773 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec96553_3747_1_162 ec96553_3747_1_93)) (Nat.add ec96553_3747_1_1476 ec96553_3747_1_1166) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3875 g T a (ec96553_3747_1_4363 g T a)

theorem ec96553_3747_1_4747 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) (Nat.add ec96553_3747_1_981 ec96553_3747_1_1016) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4192 g T a (ec96553_3747_1_4128 g T a)

theorem ec96553_3747_1_4757 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) (Nat.mul (Nat.succ (nat_lit 63)) ec96553_3747_1_2249) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2781 g T a ec96553_3747_1_2249 Bool.false (nat_lit 63) (ec96553_3747_1_4736 g T a)

theorem ec96553_3747_1_4761 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real (ec96553_3747_1_1221 g) (ec96553_3747_1_1170 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) (Nat.add ec96553_3747_1_1949 ec96553_3747_1_1395) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4488 g T a (ec96553_3747_1_3627 g T a)

theorem ec96553_3747_1_4762 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2773 g T a) ec96553_3747_1_98 ec96553_3747_1_1146 → @Eq.{1} Real ec96553_3747_1_98 ec96553_3747_1_299 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) (Nat.add ec96553_3747_1_1915 ec96553_3747_1_1146) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2783 g T a ec96553_3747_1_299 ec96553_3747_1_98 ec96553_3747_1_1915 ec96553_3747_1_1146 (ec96553_3747_1_4745 g T a)

theorem ec96553_3747_1_4767 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) (Nat.add ec96553_3747_1_1926 ec96553_3747_1_1348) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4713 g T a (ec96553_3747_1_2836 g)

theorem ec96553_3747_1_4771 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) (Nat.add ec96553_3747_1_2279 ec96553_3747_1_2290) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_4276 g T (ec96553_3747_1_4105 g T)

theorem ec96553_3747_1_4773 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @LT.lt.{0} Real Real.instLT (ec96553_3747_1_584 g T a) (ec96553_3747_1_629 g T a) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) (Nat.add ec96553_3747_1_993 ec96553_3747_1_1860) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4062 g T a (ec96553_3747_1_4306 g T a)

theorem ec96553_3747_1_4778 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) (Nat.add ec96553_3747_1_993 ec96553_3747_1_1860) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4773 g T a (ec96553_3747_1_1121 g T a)

theorem ec96553_3747_1_4781 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) (Nat.mul (Nat.succ (nat_lit 262143)) ec96553_3747_1_2178) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2747 g T a ec96553_3747_1_2178 Bool.false (nat_lit 262143) (ec96553_3747_1_4767 g T a)

theorem ec96553_3747_1_4783 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) (Nat.add ec96553_3747_1_2042 ec96553_3747_1_2121) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4523 g T a (ec96553_3747_1_3630 g T a)

theorem ec96553_3747_1_4784 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) (Nat.mul (Nat.succ (nat_lit 31)) ec96553_3747_1_2098) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2696 g T a ec96553_3747_1_2098 Bool.true (nat_lit 31) (ec96553_3747_1_4778 g T a)

theorem ec96553_3747_1_4787 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) (Nat.add ec96553_3747_1_2079 ec96553_3747_1_2085) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4281 g T a (ec96553_3747_1_4147 g T a)

theorem ec96553_3747_1_4789 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) ec96553_3747_1_1924 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) (Nat.add ec96553_3747_1_2186 ec96553_3747_1_1924) (Bool.or Bool.false Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2744 g T a ec96553_3747_1_2186 ec96553_3747_1_1924 Bool.false Bool.true (ec96553_3747_1_4781 g T a)

theorem ec96553_3747_1_4794 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) ec96553_3747_1_1908 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) (Nat.add ec96553_3747_1_2103 ec96553_3747_1_1908) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2714 g T a ec96553_3747_1_2103 ec96553_3747_1_1908 Bool.true Bool.false (ec96553_3747_1_4784 g T a)

theorem ec96553_3747_1_4800 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real (ec96553_3747_1_395 g T) (ec96553_3747_1_294 g T) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) (Nat.add ec96553_3747_1_1864 ec96553_3747_1_878) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4357 g T a (ec96553_3747_1_4087 g T a)

theorem ec96553_3747_1_4801 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) ec96553_3747_1_2344 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) (Nat.add ec96553_3747_1_2343 ec96553_3747_1_2344) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2785 g T a ec96553_3747_1_2343 ec96553_3747_1_2344 Bool.false Bool.false (ec96553_3747_1_4787 g T a)

theorem ec96553_3747_1_4802 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) (Nat.add ec96553_3747_1_1949 ec96553_3747_1_1395) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4761 g T a (ec96553_3747_1_2836 g)

theorem ec96553_3747_1_4808 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) (Nat.add ec96553_3747_1_1864 ec96553_3747_1_878) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (a : Bool) ↦ ec96553_3747_1_4800 g T a (ec96553_3747_1_2726 g T hT)

theorem ec96553_3747_1_4811 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) (Nat.mul (Nat.succ (nat_lit 524287)) ec96553_3747_1_2196) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2763 g T a ec96553_3747_1_2196 Bool.false (nat_lit 524287) (ec96553_3747_1_4802 g T a)

theorem ec96553_3747_1_4817 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) (Nat.mul (Nat.succ (nat_lit 2097151)) ec96553_3747_1_2088) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (a : Bool) ↦ ec96553_3747_1_2696 g T a ec96553_3747_1_2088 Bool.false (nat_lit 2097151) (ec96553_3747_1_4808 g T hT a)

theorem ec96553_3747_1_4827 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real (ec96553_3747_1_1365 g T) (ec96553_3747_1_1322 g T) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) (Nat.add ec96553_3747_1_1921 ec96553_3747_1_1376) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4604 g T a (ec96553_3747_1_3702 g T a)

theorem ec96553_3747_1_4834 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) (Nat.add ec96553_3747_1_1878 ec96553_3747_1_1332) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (a : Bool) ↦ ec96553_3747_1_4804 g T a (ec96553_3747_1_2890 g T hT)

theorem ec96553_3747_1_4836 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @LE.le.{0} Real Real.instLE ec96553_3747_1_638 (ec96553_3747_1_83 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) (Nat.add ec96553_3747_1_1076 ec96553_3747_1_1333) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4479 g T a (ec96553_3747_1_4145 g T a)

theorem ec96553_3747_1_4837 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) (Nat.add ec96553_3747_1_1076 ec96553_3747_1_1333) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4836 g T a (ec96553_3747_1_2651 g)

theorem ec96553_3747_1_4838 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2755 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_3747_1_558 g T a) ec96553_3747_1_489) (Nat.add ec96553_3747_1_1009 ec96553_3747_1_1055) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4366 g T a (ec96553_3747_1_4335 g T a)

theorem ec96553_3747_1_4839 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) (Nat.mul (Nat.succ (nat_lit 262143)) ec96553_3747_1_2162) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (a : Bool) ↦ ec96553_3747_1_2747 g T a ec96553_3747_1_2162 Bool.false (nat_lit 262143) (ec96553_3747_1_4834 g T hT a)

theorem ec96553_3747_1_4843 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) (Nat.mul (Nat.succ (nat_lit 639)) ec96553_3747_1_1800) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2781 g T a ec96553_3747_1_1800 Bool.false (nat_lit 639) (ec96553_3747_1_4837 g T a)

theorem ec96553_3747_1_4845 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real ec96553_3747_1_93 ec96553_3747_1_142 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) (Nat.add ec96553_3747_1_1226 ec96553_3747_1_1184) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4384 g T a (ec96553_3747_1_4364 g T a)

theorem ec96553_3747_1_4846 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) (Nat.add ec96553_3747_1_1226 ec96553_3747_1_1184) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4845 g T a ec96553_3747_1_221

theorem ec96553_3747_1_4849 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) ec96553_3747_1_2267 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) (Nat.add ec96553_3747_1_1823 ec96553_3747_1_2267) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2785 g T a ec96553_3747_1_1823 ec96553_3747_1_2267 Bool.false Bool.false (ec96553_3747_1_4843 g T a)

theorem ec96553_3747_1_4851 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) (Nat.add ec96553_3747_1_1921 ec96553_3747_1_1376) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (a : Bool) ↦ ec96553_3747_1_4827 g T a (ec96553_3747_1_2890 g T hT)

theorem ec96553_3747_1_4852 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) (Nat.mul (Nat.succ (nat_lit 639)) ec96553_3747_1_1785) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2781 g T a ec96553_3747_1_1785 Bool.false (nat_lit 639) (ec96553_3747_1_4846 g T a)

theorem ec96553_3747_1_4854 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) (Nat.mul (Nat.succ (nat_lit 524287)) ec96553_3747_1_2180) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (a : Bool) ↦ ec96553_3747_1_2763 g T a ec96553_3747_1_2180 Bool.false (nat_lit 524287) (ec96553_3747_1_4851 g T hT a)

theorem ec96553_3747_1_4855 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) ec96553_3747_1_1756 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) (Nat.add ec96553_3747_1_1815 ec96553_3747_1_1756) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2785 g T a ec96553_3747_1_1815 ec96553_3747_1_1756 Bool.false Bool.false (ec96553_3747_1_4852 g T a)

theorem ec96553_3747_1_4857 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) (Nat.add ec96553_3747_1_1880 ec96553_3747_1_2259) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_3823 g T (ec96553_3747_1_4650 g T)

theorem ec96553_3747_1_4858 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) ec96553_3747_1_2199 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) (Nat.add ec96553_3747_1_2185 ec96553_3747_1_2199) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (a : Bool) ↦ ec96553_3747_1_2761 g T a ec96553_3747_1_2185 ec96553_3747_1_2199 Bool.false Bool.false (ec96553_3747_1_4854 g T hT a)

theorem ec96553_3747_1_4864 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) ec96553_3747_1_2466 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) (Nat.add ec96553_3747_1_2373 ec96553_3747_1_2466) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_2623 g T ec96553_3747_1_2373 ec96553_3747_1_2466 Bool.false Bool.false (ec96553_3747_1_4857 g T)

theorem ec96553_3747_1_4867 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real ec96553_3747_1_638 ec96553_3747_1_98 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) (Nat.add ec96553_3747_1_1160 ec96553_3747_1_1056) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4417 g T a (ec96553_3747_1_4448 g T a)

theorem ec96553_3747_1_4868 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) (Nat.add ec96553_3747_1_1160 ec96553_3747_1_1056) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4867 g T a ec96553_3747_1_1050

theorem ec96553_3747_1_4870 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @LE.le.{0} Real Real.instLE ec96553_3747_1_485 ec96553_3747_1_148 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) (Nat.add ec96553_3747_1_1054 ec96553_3747_1_1225) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4512 g T a (ec96553_3747_1_4355 g T a)

theorem ec96553_3747_1_4871 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) (Nat.add ec96553_3747_1_1054 ec96553_3747_1_1225) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4870 g T a ec96553_3747_1_344

theorem ec96553_3747_1_4872 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @LE.le.{0} Real Real.instLE (ec96553_3747_1_781 g T) (ec96553_3747_1_803 g T a) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) (Nat.add ec96553_3747_1_1062 ec96553_3747_1_1642) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3905 g T a (ec96553_3747_1_4669 g T a)

theorem ec96553_3747_1_4875 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) (Nat.mul (Nat.succ (nat_lit 639)) ec96553_3747_1_1702) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2781 g T a ec96553_3747_1_1702 Bool.false (nat_lit 639) (ec96553_3747_1_4868 g T a)

theorem ec96553_3747_1_4876 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) (Nat.add ec96553_3747_1_1017 ec96553_3747_1_1053) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4463 g T a (ec96553_3747_1_4426 g T a)

theorem ec96553_3747_1_4877 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) (Nat.mul (Nat.succ (nat_lit 24)) ec96553_3747_1_1742) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2781 g T a ec96553_3747_1_1742 Bool.false (nat_lit 24) (ec96553_3747_1_4871 g T a)

theorem ec96553_3747_1_4878 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @LT.lt.{0} Real Real.instLT (ec96553_3747_1_584 g T a) (ec96553_3747_1_629 g T a) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) (Nat.add ec96553_3747_1_1032 ec96553_3747_1_1920) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4393 g T a (ec96553_3747_1_4517 g T a)

theorem ec96553_3747_1_4879 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) ec96553_3747_1_2160 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) (Nat.add ec96553_3747_1_1717 ec96553_3747_1_2160) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2785 g T a ec96553_3747_1_1717 ec96553_3747_1_2160 Bool.false Bool.false (ec96553_3747_1_4875 g T a)

theorem ec96553_3747_1_4880 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) (Nat.add ec96553_3747_1_1032 ec96553_3747_1_1920) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4878 g T a (ec96553_3747_1_1121 g T a)

theorem ec96553_3747_1_4889 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) (Nat.mul (Nat.succ (nat_lit 7)) ec96553_3747_1_2138) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2763 g T a ec96553_3747_1_2138 Bool.true (nat_lit 7) (ec96553_3747_1_4880 g T a)

theorem ec96553_3747_1_4890 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real (ec96553_3747_1_924 g) (ec96553_3747_1_686 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) (Nat.add ec96553_3747_1_1275 ec96553_3747_1_1985) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4292 g T a (ec96553_3747_1_4601 g T a)

theorem ec96553_3747_1_4895 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) ec96553_3747_1_1933 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) (Nat.add ec96553_3747_1_2147 ec96553_3747_1_1933) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2761 g T a ec96553_3747_1_2147 ec96553_3747_1_1933 Bool.true Bool.false (ec96553_3747_1_4889 g T a)

theorem ec96553_3747_1_4896 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) (Nat.add ec96553_3747_1_1275 ec96553_3747_1_1985) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4890 g T a (ec96553_3747_1_2769 g)

theorem ec96553_3747_1_4900 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) (Nat.mul (Nat.succ (nat_lit 63)) ec96553_3747_1_2194) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2781 g T a ec96553_3747_1_2194 Bool.false (nat_lit 63) (ec96553_3747_1_4896 g T a)

theorem ec96553_3747_1_4906 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real (ec96553_3747_1_1365 g T) (ec96553_3747_1_1322 g T) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) (Nat.add ec96553_3747_1_1927 ec96553_3747_1_1410) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4722 g T a (ec96553_3747_1_3952 g T a)

theorem ec96553_3747_1_4907 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) (Nat.add ec96553_3747_1_1645 ec96553_3747_1_2106) (Bool.or Bool.false Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_4495 g T (ec96553_3747_1_4534 g T)

theorem ec96553_3747_1_4908 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) (Nat.add ec96553_3747_1_2292 ec96553_3747_1_2321) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4671 g T a (ec96553_3747_1_4208 g T a)

theorem ec96553_3747_1_4913 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) (Nat.add ec96553_3747_1_1816 ec96553_3747_1_2304) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4494 g T a (ec96553_3747_1_4538 g T a)

theorem ec96553_3747_1_4914 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) ec96553_3747_1_2335 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) (Nat.add ec96553_3747_1_2274 ec96553_3747_1_2335) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_2623 g T ec96553_3747_1_2274 ec96553_3747_1_2335 Bool.true Bool.false (ec96553_3747_1_4907 g T)

theorem ec96553_3747_1_4916 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) ec96553_3747_1_2480 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) (Nat.add ec96553_3747_1_2397 ec96553_3747_1_2480) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2714 g T a ec96553_3747_1_2397 ec96553_3747_1_2480 Bool.false Bool.false (ec96553_3747_1_4913 g T a)

theorem ec96553_3747_1_4919 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) (Nat.add ec96553_3747_1_2224 ec96553_3747_1_1886) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4519 g T a (ec96553_3747_1_4568 g T a)

theorem ec96553_3747_1_4920 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) ec96553_3747_1_2380 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) (Nat.add ec96553_3747_1_2357 ec96553_3747_1_2380) (Bool.or Bool.false Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2744 g T a ec96553_3747_1_2357 ec96553_3747_1_2380 Bool.false Bool.true (ec96553_3747_1_4919 g T a)

theorem ec96553_3747_1_4922 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) (Nat.add ec96553_3747_1_1927 ec96553_3747_1_1410) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (a : Bool) ↦ ec96553_3747_1_4906 g T a (ec96553_3747_1_2890 g T hT)

theorem ec96553_3747_1_4923 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) (Nat.add ec96553_3747_1_1620 ec96553_3747_1_2071) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_4461 g T (ec96553_3747_1_4639 g T)

theorem ec96553_3747_1_4927 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real (ec96553_3747_1_358 g) (ec96553_3747_1_257 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) (Nat.add ec96553_3747_1_1317 ec96553_3747_1_1916) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4221 g T a (ec96553_3747_1_4723 g T a)

theorem ec96553_3747_1_4931 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) (Nat.mul (Nat.succ (nat_lit 63)) ec96553_3747_1_2187) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (a : Bool) ↦ ec96553_3747_1_2781 g T a ec96553_3747_1_2187 Bool.false (nat_lit 63) (ec96553_3747_1_4922 g T hT a)

theorem ec96553_3747_1_4935 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) (Nat.add ec96553_3747_1_1317 ec96553_3747_1_1916) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4927 g T a (ec96553_3747_1_2806 g)

theorem ec96553_3747_1_4937 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) ec96553_3747_1_2197 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) (Nat.add ec96553_3747_1_2190 ec96553_3747_1_2197) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (a : Bool) ↦ ec96553_3747_1_2785 g T a ec96553_3747_1_2190 ec96553_3747_1_2197 Bool.false Bool.false (ec96553_3747_1_4931 g T hT a)

theorem ec96553_3747_1_4939 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) (Nat.mul (Nat.succ (nat_lit 63)) ec96553_3747_1_2172) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2781 g T a ec96553_3747_1_2172 Bool.false (nat_lit 63) (ec96553_3747_1_4935 g T a)

theorem ec96553_3747_1_4941 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) ec96553_3747_1_2252 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) (Nat.add ec96553_3747_1_2177 ec96553_3747_1_2252) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2785 g T a ec96553_3747_1_2177 ec96553_3747_1_2252 Bool.false Bool.false (ec96553_3747_1_4939 g T a)

theorem ec96553_3747_1_4953 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) (Nat.add ec96553_3747_1_2103 ec96553_3747_1_1908) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4794 g T a (ec96553_3747_1_4278 g T a)

theorem ec96553_3747_1_4954 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real ec96553_3747_1_98 ec96553_3747_1_299 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) (Nat.add ec96553_3747_1_1915 ec96553_3747_1_1146) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4762 g T a (ec96553_3747_1_4391 g T a)

theorem ec96553_3747_1_4955 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) (Nat.add ec96553_3747_1_1915 ec96553_3747_1_1146) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4954 g T a ec96553_3747_1_338

theorem ec96553_3747_1_4956 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) (Nat.add ec96553_3747_1_1106 ec96553_3747_1_1683) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4938 g T a (ec96553_3747_1_2947 g T a)

theorem ec96553_3747_1_4958 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) (Nat.mul (Nat.succ (nat_lit 639)) ec96553_3747_1_2157) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2781 g T a ec96553_3747_1_2157 Bool.false (nat_lit 639) (ec96553_3747_1_4955 g T a)

theorem ec96553_3747_1_4959 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) (Nat.mul (Nat.succ (nat_lit 3)) ec96553_3747_1_2046) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2747 g T a ec96553_3747_1_2046 Bool.true (nat_lit 3) (ec96553_3747_1_4956 g T a)

theorem ec96553_3747_1_4961 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) ec96553_3747_1_2226 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) (Nat.add ec96553_3747_1_2063 ec96553_3747_1_2226) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2744 g T a ec96553_3747_1_2063 ec96553_3747_1_2226 Bool.true Bool.false (ec96553_3747_1_4959 g T a)

theorem ec96553_3747_1_4964 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @LE.le.{0} Real Real.instLE (ec96553_3747_1_1220 g T a) (ec96553_3747_1_799 g T a) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) (Nat.add ec96553_3747_1_1126 ec96553_3747_1_1664) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4247 g T a (ec96553_3747_1_4838 g T a)

theorem ec96553_3747_1_4965 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) (Nat.add ec96553_3747_1_1578 ec96553_3747_1_2253) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_4555 g T (ec96553_3747_1_4724 g T)

theorem ec96553_3747_1_4968 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) (Nat.add ec96553_3747_1_2324 ec96553_3747_1_2309) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4627 g T a (ec96553_3747_1_4711 g T a)

theorem ec96553_3747_1_4969 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) (Nat.add ec96553_3747_1_1820 ec96553_3747_1_2308) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4647 g T a (ec96553_3747_1_4689 g T a)

theorem ec96553_3747_1_4974 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) ec96553_3747_1_2489 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) (Nat.add ec96553_3747_1_2407 ec96553_3747_1_2489) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2744 g T a ec96553_3747_1_2407 ec96553_3747_1_2489 Bool.false Bool.false (ec96553_3747_1_4969 g T a)

theorem ec96553_3747_1_4980 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) (Nat.add ec96553_3747_1_1823 ec96553_3747_1_2267) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4849 g T a (ec96553_3747_1_4462 g T a)

theorem ec96553_3747_1_4981 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) (Nat.add ec96553_3747_1_2175 ec96553_3747_1_2094) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (a : Bool) ↦ ec96553_3747_1_4606 g T hT a (ec96553_3747_1_4817 g T hT a)

theorem ec96553_3747_1_4984 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) ec96553_3747_1_2283 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) (Nat.add ec96553_3747_1_2369 ec96553_3747_1_2283) (Bool.or Bool.false Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (a : Bool) ↦ ec96553_3747_1_2714 g T a ec96553_3747_1_2369 ec96553_3747_1_2283 Bool.false Bool.true (ec96553_3747_1_4981 g T hT a)

theorem ec96553_3747_1_4987 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) (Nat.add ec96553_3747_1_1837 ec96553_3747_1_2269) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_3870 g T (ec96553_3747_1_4923 g T)

theorem ec96553_3747_1_4988 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) ec96553_3747_1_2395 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) (Nat.add ec96553_3747_1_2378 ec96553_3747_1_2395) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_2623 g T ec96553_3747_1_2378 ec96553_3747_1_2395 Bool.false Bool.false (ec96553_3747_1_4987 g T)

theorem ec96553_3747_1_4990 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) (Nat.add ec96553_3747_1_1760 ec96553_3747_1_1707) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (a : Bool) ↦ ec96553_3747_1_4705 g T a (ec96553_3747_1_4727 g T hT a)

theorem ec96553_3747_1_5003 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) (Nat.add ec96553_3747_1_2343 ec96553_3747_1_2344) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4801 g T a (ec96553_3747_1_4783 g T a)

theorem ec96553_3747_1_5006 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) ec96553_3747_1_2505 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) (Nat.add ec96553_3747_1_2511 ec96553_3747_1_2505) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2785 g T a ec96553_3747_1_2511 ec96553_3747_1_2505 Bool.false Bool.false (ec96553_3747_1_5003 g T a)

theorem ec96553_3747_1_5007 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) (Nat.add ec96553_3747_1_2147 ec96553_3747_1_1933) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4895 g T a (ec96553_3747_1_4611 g T a)

theorem ec96553_3747_1_5008 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) ec96553_3747_1_2361 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) (Nat.add ec96553_3747_1_2333 ec96553_3747_1_2361) (Bool.or Bool.true Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2761 g T a ec96553_3747_1_2333 ec96553_3747_1_2361 Bool.true Bool.true (ec96553_3747_1_5007 g T a)

theorem ec96553_3747_1_5009 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) (Nat.add ec96553_3747_1_2207 ec96553_3747_1_2314) (Bool.or Bool.false Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4406 g T a (ec96553_3747_1_4953 g T a)

theorem ec96553_3747_1_5014 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) ec96553_3747_1_2504 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) (Nat.add ec96553_3747_1_2458 ec96553_3747_1_2504) (Bool.or Bool.true Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2714 g T a ec96553_3747_1_2458 ec96553_3747_1_2504 Bool.true Bool.true (ec96553_3747_1_5009 g T a)

theorem ec96553_3747_1_5020 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) (Nat.add ec96553_3747_1_2373 ec96553_3747_1_2466) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_4864 g T (ec96553_3747_1_4771 g T)

theorem ec96553_3747_1_5025 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) (Nat.add ec96553_3747_1_2185 ec96553_3747_1_2199) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (a : Bool) ↦ ec96553_3747_1_4858 g T hT a (ec96553_3747_1_4811 g T a)

theorem ec96553_3747_1_5026 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) ec96553_3747_1_2305 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) (Nat.add ec96553_3747_1_2400 ec96553_3747_1_2305) (Bool.or Bool.false Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (a : Bool) ↦ ec96553_3747_1_2761 g T a ec96553_3747_1_2400 ec96553_3747_1_2305 Bool.false Bool.true (ec96553_3747_1_5025 g T hT a)

theorem ec96553_3747_1_5028 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) (Nat.add ec96553_3747_1_2063 ec96553_3747_1_2226) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4961 g T a (ec96553_3747_1_4524 g T a)

theorem ec96553_3747_1_5032 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) (Nat.add ec96553_3747_1_2084 ec96553_3747_1_2294) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3171 g T a (ec96553_3747_1_5024 g T a)

theorem ec96553_3747_1_5033 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) ec96553_3747_1_2424 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) (Nat.add ec96553_3747_1_2429 ec96553_3747_1_2424) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2744 g T a ec96553_3747_1_2429 ec96553_3747_1_2424 Bool.false Bool.false (ec96553_3747_1_5032 g T a)

theorem ec96553_3747_1_5035 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) (Nat.add ec96553_3747_1_1815 ec96553_3747_1_1756) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4855 g T a (ec96553_3747_1_4877 g T a)

theorem ec96553_3747_1_5037 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) (Nat.add ec96553_3747_1_2177 ec96553_3747_1_2252) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4941 g T a (ec96553_3747_1_4757 g T a)

theorem ec96553_3747_1_5038 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) ec96553_3747_1_2374 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) (Nat.add ec96553_3747_1_2248 ec96553_3747_1_2374) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2785 g T a ec96553_3747_1_2248 ec96553_3747_1_2374 Bool.false Bool.false (ec96553_3747_1_5035 g T a)

theorem ec96553_3747_1_5040 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) ec96553_3747_1_2403 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) (Nat.add ec96553_3747_1_2416 ec96553_3747_1_2403) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2785 g T a ec96553_3747_1_2416 ec96553_3747_1_2403 Bool.false Bool.false (ec96553_3747_1_5037 g T a)

theorem ec96553_3747_1_5042 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) (Nat.add ec96553_3747_1_2397 ec96553_3747_1_2480) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4916 g T a (ec96553_3747_1_4908 g T a)

theorem ec96553_3747_1_5044 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) (Nat.add ec96553_3747_1_2190 ec96553_3747_1_2197) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (a : Bool) ↦ ec96553_3747_1_4937 g T hT a (ec96553_3747_1_4900 g T a)

theorem ec96553_3747_1_5045 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) (Nat.add ec96553_3747_1_1717 ec96553_3747_1_2160) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4879 g T a (ec96553_3747_1_4958 g T a)

theorem ec96553_3747_1_5051 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) (Nat.add ec96553_3747_1_2274 ec96553_3747_1_2335) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_4914 g T (ec96553_3747_1_4965 g T)

theorem ec96553_3747_1_5052 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) ec96553_3747_1_2600 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) (Nat.add ec96553_3747_1_2484 ec96553_3747_1_2600) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_2623 g T ec96553_3747_1_2484 ec96553_3747_1_2600 Bool.true Bool.false (ec96553_3747_1_5051 g T)

theorem ec96553_3747_1_5060 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) (Nat.add ec96553_3747_1_2378 ec96553_3747_1_2395) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_4988 g T (ec96553_3747_1_4957 g T)

theorem ec96553_3747_1_5061 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) (Nat.add ec96553_3747_1_2407 ec96553_3747_1_2489) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4974 g T a (ec96553_3747_1_4968 g T a)

theorem ec96553_3747_1_5062 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) ec96553_3747_1_2640 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) (Nat.add ec96553_3747_1_2551 ec96553_3747_1_2640) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_2623 g T ec96553_3747_1_2551 ec96553_3747_1_2640 Bool.false Bool.false (ec96553_3747_1_5060 g T)

theorem ec96553_3747_1_5063 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) (Nat.add ec96553_3747_1_2356 ec96553_3747_1_2307) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4595 g T a (ec96553_3747_1_5045 g T a)

theorem ec96553_3747_1_5064 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) (Nat.add ec96553_3747_1_2357 ec96553_3747_1_2380) (Bool.or Bool.false Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4920 g T a (ec96553_3747_1_5028 g T a)

theorem ec96553_3747_1_5065 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) ec96553_3747_1_2506 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) (Nat.add ec96553_3747_1_2526 ec96553_3747_1_2506) (Bool.or Bool.true Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2744 g T a ec96553_3747_1_2526 ec96553_3747_1_2506 Bool.true Bool.true (ec96553_3747_1_5064 g T a)

theorem ec96553_3747_1_5069 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) (Nat.add ec96553_3747_1_2222 ec96553_3747_1_2221) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (a : Bool) ↦ ec96553_3747_1_4999 g T a (ec96553_3747_1_4990 g T hT a)

theorem ec96553_3747_1_5073 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) (Nat.add ec96553_3747_1_2248 ec96553_3747_1_2374) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_5038 g T a (ec96553_3747_1_4980 g T a)

theorem ec96553_3747_1_5074 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) ec96553_3747_1_2581 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) (Nat.add ec96553_3747_1_2487 ec96553_3747_1_2581) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2785 g T a ec96553_3747_1_2487 ec96553_3747_1_2581 Bool.false Bool.false (ec96553_3747_1_5073 g T a)

theorem ec96553_3747_1_5082 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) (Nat.add ec96553_3747_1_2484 ec96553_3747_1_2600) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_5052 g T (ec96553_3747_1_5020 g T)

theorem ec96553_3747_1_5083 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) (Nat.add ec96553_3747_1_2416 ec96553_3747_1_2403) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (a : Bool) ↦ ec96553_3747_1_5040 g T a (ec96553_3747_1_5044 g T hT a)

theorem ec96553_3747_1_5084 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) ec96553_3747_1_2796 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) (Nat.add ec96553_3747_1_2770 ec96553_3747_1_2796) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_2623 g T ec96553_3747_1_2770 ec96553_3747_1_2796 Bool.true Bool.false (ec96553_3747_1_5082 g T)

theorem ec96553_3747_1_5085 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) (Nat.add ec96553_3747_1_2511 ec96553_3747_1_2505) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_5006 g T a (ec96553_3747_1_5063 g T a)

theorem ec96553_3747_1_5086 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) (Nat.add ec96553_3747_1_2429 ec96553_3747_1_2424) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (a : Bool) ↦ ec96553_3747_1_5033 g T a (ec96553_3747_1_5069 g T hT a)

theorem ec96553_3747_1_5087 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) ec96553_3747_1_2728 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2731 g T a) (Nat.add ec96553_3747_1_2595 ec96553_3747_1_2728) (Bool.or Bool.false Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (a : Bool) ↦ ec96553_3747_1_2744 g T a ec96553_3747_1_2595 ec96553_3747_1_2728 Bool.false Bool.true (ec96553_3747_1_5086 g T hT a)

theorem ec96553_3747_1_5090 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) (Nat.add ec96553_3747_1_2487 ec96553_3747_1_2581) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (a : Bool) ↦ ec96553_3747_1_5074 g T a (ec96553_3747_1_5083 g T hT a)

theorem ec96553_3747_1_5091 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) ec96553_3747_1_2788 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) (Nat.add ec96553_3747_1_2750 ec96553_3747_1_2788) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (a : Bool) ↦ ec96553_3747_1_2785 g T a ec96553_3747_1_2750 ec96553_3747_1_2788 Bool.false Bool.false (ec96553_3747_1_5090 g T hT a)

theorem ec96553_3747_1_5097 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2616 g T) (Nat.mul (Nat.succ n) k) s :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_2626 g T

theorem ec96553_3747_1_5101 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec96553_3747_1_365 g T) (ec96553_3747_1_570 g)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ ec96553_3747_1_2813 g T hT

theorem ec96553_3747_1_5102 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec96553_3747_1_762 g T) (ec96553_3747_1_224 g T) → False :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (h : OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec96553_3747_1_762 g T) (ec96553_3747_1_224 g T)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 5145136) ec96553_3747_1_796 (ec96553_3747_1_2605 g T) (Nat.add ec96553_3747_1_2770 ec96553_3747_1_2796) (ec96553_3747_1_5084 g T (ec96553_3747_1_5062 g T (ec96553_3747_1_4996 g T hT (ec96553_3747_1_4946 g T hT (ec96553_3747_1_2623 g T ec96553_3747_1_1843 ec96553_3747_1_2067 Bool.false Bool.false (ec96553_3747_1_5097 g T ec96553_3747_1_1833 Bool.false (nat_lit 127) (ec96553_3747_1_3842 g T (ec96553_3747_1_1224 g T (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 36) ec96553_3747_1_118 (ec96553_3747_1_988 g T) (Nat.add ec96553_3747_1_303 ec96553_3747_1_448) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec96553_3747_1_5095 g T) (nat_lit 0) (ec96553_3747_1_149 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec96553_3747_1_5099 g T)) (ec96553_3747_1_5098 g T (nat_lit 1) (ec96553_3747_1_5095 g T) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 36)) (ec96553_3747_1_5100 g T)) (nat_lit 7) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec96553_3747_1_5099 g T) ec96553_3747_1_303 ec96553_3747_1_448 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec96553_3747_1_5099 g T) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec96553_3747_1_5092 g T) (nat_lit 0) ec96553_3747_1_230 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec96553_3747_1_5099 g T)) (ec96553_3747_1_5096 g T ec96553_3747_1_50 (ec96553_3747_1_5092 g T) (ec96553_3747_1_5094 g T) (ec96553_3747_1_5093 g T)) (ec96553_3747_1_5101 g T hT)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec96553_3747_1_5099 g T) (ec96553_3747_1_5092 g T) (ec96553_3747_1_224 g T) ec96553_3747_1_263 ec96553_3747_1_276 (ec96553_3747_1_5098 g T ec96553_3747_1_50 (ec96553_3747_1_5092 g T) (ec96553_3747_1_5094 g T) (ec96553_3747_1_5093 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec96553_3747_1_5099 g T) (ec96553_3747_1_5095 g T) ec96553_3747_1_176 (nat_lit 8) (ec96553_3747_1_5096 g T (nat_lit 1) (ec96553_3747_1_5095 g T) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 36)) (ec96553_3747_1_5100 g T))) h)))))) (ec96553_3747_1_5097 g T ec96553_3747_1_2058 Bool.false (nat_lit 127) (ec96553_3747_1_4618 g T (ec96553_3747_1_836 g T (ec96553_3747_1_5095 g T) (ec96553_3747_1_5101 g T hT) h)))))))) (@Eq.refl.{1} Bool Bool.true)

theorem ec96553_3747_1_5103 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → (@LT.lt.{0} Real Real.instLT (ec96553_3747_1_224 g T) (ec96553_3747_1_762 g T) → False) → False :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.splitGuard (ec96553_3747_1_762 g T) (ec96553_3747_1_224 g T) (ec96553_3747_1_5102 g T hT)

theorem ec96553_3747_1_5109 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec96553_3747_1_365 g T) (ec96553_3747_1_570 g)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ ec96553_3747_1_2813 g T hT

theorem ec96553_3747_1_5110 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) (Nat.add k l) (Bool.or s t) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2694 g T a

theorem ec96553_3747_1_5112 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) (Nat.mul (Nat.succ n) k) s :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2700 g T a

theorem ec96553_3747_1_5114 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) (Nat.mul (Nat.succ n) k) s :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2781 g T a

theorem ec96553_3747_1_5118 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) (Nat.add k l) (Bool.or s t) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2785 g T a

theorem ec96553_3747_1_5127 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (a : Bool), Not (@LE.le.{0} Real Real.instLE (ec96553_3747_1_1191 g T a) (ec96553_3747_1_1331 g T)) → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec96553_3747_1_5106 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec96553_3747_1_5116 g T a)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (a : Bool) (h : Not (@LE.le.{0} Real Real.instLE (ec96553_3747_1_1191 g T a) (ec96553_3747_1_1331 g T))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.true (ec96553_3747_1_5106 g T) (ec96553_3747_1_5116 g T a) (ec96553_3747_1_5126 g T a h) (ec96553_3747_1_2889 g T hT)

theorem ec96553_3747_1_5134 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) (Nat.add k l) (Bool.or s t) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_5118 g T a

theorem ec96553_3747_1_5137 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) (Nat.mul (Nat.succ n) k) s :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_5114 g T a

theorem ec96553_3747_1_5143 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) (Nat.add k l) (Bool.or s t) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_5110 g T a

theorem ec96553_3747_1_5146 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec96553_3747_1_365 g T) (ec96553_3747_1_570 g)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ ec96553_3747_1_5109 g T hT

theorem ec96553_3747_1_5147 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) (Nat.mul (Nat.succ n) k) s :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_5112 g T a

theorem ec96553_3747_1_5149 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (a : Bool), Not (@LE.le.{0} Real Real.instLE (ec96553_3747_1_1191 g T a) (ec96553_3747_1_1331 g T)) → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec96553_3747_1_5106 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec96553_3747_1_5116 g T a)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (a : Bool) (h : Not (@LE.le.{0} Real Real.instLE (ec96553_3747_1_1191 g T a) (ec96553_3747_1_1331 g T))) ↦ ec96553_3747_1_5127 g T hT a h

theorem ec96553_3747_1_5150 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (a : Bool), Not (@LE.le.{0} Real Real.instLE (ec96553_3747_1_1191 g T a) (ec96553_3747_1_1331 g T)) → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt (ec96553_3747_1_224 g T) (ec96553_3747_1_5105 g T) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) (ec96553_3747_1_5131 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 4) (ec96553_3747_1_5140 g T a)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (a : Bool) (h : Not (@LE.le.{0} Real Real.instLE (ec96553_3747_1_1191 g T a) (ec96553_3747_1_1331 g T))) (h_1 : OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt (ec96553_3747_1_224 g T) (ec96553_3747_1_5105 g T)) ↦ ec96553_3747_1_108 (nat_lit 4) (ec96553_3747_1_5131 g T) (ec96553_3747_1_5140 g T a) (ec96553_3747_1_5146 g T hT) (ec96553_3747_1_3145 g T a (ec96553_3747_1_5144 g T a ec96553_3747_1_2795 ec96553_3747_1_2804 Bool.true Bool.true (ec96553_3747_1_5144 g T a ec96553_3747_1_2552 ec96553_3747_1_2631 Bool.true Bool.false (ec96553_3747_1_5144 g T a ec96553_3747_1_2210 ec96553_3747_1_2472 Bool.true Bool.false (ec96553_3747_1_5144 g T a ec96553_3747_1_1801 ec96553_3747_1_1640 Bool.true Bool.true (ec96553_3747_1_5135 g T a ec96553_3747_1_1777 Bool.true (nat_lit 3) (ec96553_3747_1_4652 g T a (ec96553_3747_1_5148 g T a h))) (ec96553_3747_1_4850 g T a)) (ec96553_3747_1_5072 g T a)) (ec96553_3747_1_5061 g T a)) (ec96553_3747_1_5087 g T hT a (ec96553_3747_1_5065 g T a (ec96553_3747_1_5144 g T a ec96553_3747_1_2329 ec96553_3747_1_2345 Bool.true Bool.true (ec96553_3747_1_5144 g T a ec96553_3747_1_1821 ec96553_3747_1_2164 Bool.true Bool.false (ec96553_3747_1_5135 g T a ec96553_3747_1_1786 Bool.true (nat_lit 262143) (ec96553_3747_1_4643 g T a (ec96553_3747_1_5149 g T hT a h))) (ec96553_3747_1_4839 g T hT a)) (ec96553_3747_1_4789 g T a (ec96553_3747_1_4352 g T a h_1)))))))

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_ProbeBounds
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

-- Plan.Point.dvd_S


/-!
# Size and divisibility bounds for the probes

We bound the ℓ¹-norm of each row in terms of the degree, the input radius and
the coefficient norm. The row bound controls the cost of taking linear
combinations of columns. At the target, the degree saving of the first probe
at infinity and the large divisor of the second probe give the required gain.
-/

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement

open Real (exp log)
open MvPolynomial OAI.NumberTheory.Transcendence.PolyAction OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

variable (g : JetAgreement)

lemma q_norm (a : Bool) : ‖g.plan.q a‖ ≤ exp g.R := by
  cases a
  · rw [show g.plan.q false = 1 from rfl, norm_one]
    exact Real.one_le_exp g.R_nn
  · exact g.norm

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
end
end


