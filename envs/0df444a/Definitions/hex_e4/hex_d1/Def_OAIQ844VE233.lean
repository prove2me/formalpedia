-- Prove2me | Definitions.hex_e4.hex_d1.Def_OAIQ844VE233
-- name    : OAIQ844VE233
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T18:47:57.048376+00:00
-- url     : https://prove2.me/theorems/e4d15607-e266-5e9a-9af7-fea9f3899b6e
-- title:
--   Definitions bundle OAIQ844VE233 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 289 declarations of OpenAI's Lean: 11 definitions and 278 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_1342`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_1343`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_1344`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_1345`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_1346`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_1347`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_1348`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_1349`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_1352`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_1353`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_134`.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_ArchimedeanGain`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ArchimedeanGain.lean), [`EffectiveVojta_Jacobian_ChartBound`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ChartBound.lean), [`EffectiveVojta_Jacobian_LabelLifts`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/LabelLifts.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE219`, `OAIQ844VE220` and `OAIQ844VE221` of this split.
--
--   **Imported by** (directly, in this split): the bundle `OAIQ844VE249`.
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
import Mathlib.Order.Filter.FilterProduct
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
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.WittVector.Identities
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.ProxyType
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_f9.hex_55.Def_OAIQ844VE219
import Definitions.hex_30.hex_65.Def_OAIQ844VE220
import Definitions.hex_02.hex_fb.Def_OAIQ844VE221

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_ArchimedeanGain
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Gain at infinity

The product formula for the common divisor of the Jacobian powers
gives a strict weighted degree inequality if the volume estimate fails.
-/

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame

open OAI.NumberTheory.Transcendence.Arith Gauge
open Real (log)

open OAI.NumberTheory.Vojta.Geometry.Boundary (logv hasMean_logv light_choice logv_intCast)

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] {C : Frame I A}

variable {n H : ℝ} {u : LabelData I A}

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4626 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16692) ec1702_3440_1_584 (ec1702_3440_1_3960 I A ec_h0 C n)) ec1702_3440_1_306 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_584 (nat_lit 1)) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_3982 I A ec_h0 C n (nat_lit 1) ec1702_3440_1_306 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16692)) (ec1702_3440_1_4575 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4691 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8756) ec1702_3440_1_619 (ec1702_3440_1_4293 I A ec_h0 C n)) ec1702_3440_1_306 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_619 (nat_lit 1)) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4298 I A ec_h0 C n (nat_lit 1) ec1702_3440_1_306 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8756)) (ec1702_3440_1_4679 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4903 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29033985212416) ec1702_3440_1_1922 (ec1702_3440_1_4536 I A ec_h0 C n)) ec1702_3440_1_1332 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_1922 ec1702_3440_1_1691) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4545 I A ec_h0 C n ec1702_3440_1_1691 ec1702_3440_1_1332 (ec1702_3440_1_4339 I A ec_h0 C n) (ec1702_3440_1_4773 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4915 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4632 I A ec_h0 C n) (ec1702_3440_1_2335 I A C n) ec1702_3440_1_1983 → @Eq.{1} Real (ec1702_3440_1_2708 I A C n) (ec1702_3440_1_2335 I A C n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4632 I A ec_h0 C n) (Nat.add ec1702_3440_1_2830 ec1702_3440_1_1983) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4641 I A ec_h0 C n (ec1702_3440_1_2708 I A C n) (ec1702_3440_1_2335 I A C n) ec1702_3440_1_2830 ec1702_3440_1_1983 (ec1702_3440_1_4635 I A ec_h0 C n ec1702_3440_1_1741 (ec1702_3440_1_2708 I A C n) (ec1702_3440_1_4600 I A ec_h0 C n) (ec1702_3440_1_4724 I A ec_h0 C n))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4923 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4632 I A ec_h0 C n) (ec1702_3440_1_3075 I A ec_h0 C n) ec1702_3440_1_2867 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4632 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec1702_3440_1_2708 I A C n) (ec1702_3440_1_3075 I A ec_h0 C n)) (Nat.add ec1702_3440_1_2832 ec1702_3440_1_2867) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4642 I A ec_h0 C n (ec1702_3440_1_2708 I A C n) (ec1702_3440_1_3075 I A ec_h0 C n) ec1702_3440_1_2832 ec1702_3440_1_2867 (ec1702_3440_1_4633 I A ec_h0 C n ec1702_3440_1_1741 (ec1702_3440_1_2708 I A C n) (ec1702_3440_1_4600 I A ec_h0 C n) (ec1702_3440_1_4724 I A ec_h0 C n))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4969 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_2381 n) (Nat.add ec1702_3440_1_729 ec1702_3440_1_911) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec1702_3440_1_2381 n) ec1702_3440_1_418 (ec1702_3440_1_272 n) ec1702_3440_1_729 ec1702_3440_1_911 (ec1702_3440_1_2456 n ec1702_3440_1_306 ec1702_3440_1_571 (nat_lit 425) (ec1702_3440_1_2403 n (nat_lit 1) ec1702_3440_1_306 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 13784)) (ec1702_3440_1_3831 n))) (ec1702_3440_1_2433 n (ec1702_3440_1_60 n) ec1702_3440_1_802 (nat_lit 128) (ec1702_3440_1_2382 n ec1702_3440_1_58 (ec1702_3440_1_60 n) ec1702_3440_1_756 (ec1702_3440_1_3583 n))) (ec1702_3440_1_4934 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4975 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_2381 n) (Nat.mul (Nat.succ (nat_lit 5)) ec1702_3440_1_1445) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_2436 n ec1702_3440_1_1445 Bool.false (nat_lit 5) (ec1702_3440_1_4969 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4985 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_2381 n) ec1702_3440_1_1657 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_2381 n) (Nat.add ec1702_3440_1_1570 ec1702_3440_1_1657) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec1702_3440_1_2381 n) ec1702_3440_1_1570 ec1702_3440_1_1657 Bool.false Bool.false (ec1702_3440_1_4975 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4999 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2066035336255469786904) ec1702_3440_1_1857 (ec1702_3440_1_4629 I A ec_h0 C n)) (ec1702_3440_1_2961 I A ec_h0 C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_1857 ec1702_3440_1_1681) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4633 I A ec_h0 C n ec1702_3440_1_1681 (ec1702_3440_1_2961 I A ec_h0 C) (ec1702_3440_1_4576 I A ec_h0 C n) (ec1702_3440_1_4777 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5016 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29033985212416) ec1702_3440_1_1922 (ec1702_3440_1_4536 I A ec_h0 C n)) ec1702_3440_1_167 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_1922 ec1702_3440_1_1623) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4545 I A ec_h0 C n ec1702_3440_1_1623 ec1702_3440_1_167 (ec1702_3440_1_4315 I A ec_h0 C n) (ec1702_3440_1_4901 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5019 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_2381 n) (Nat.add ec1702_3440_1_1570 ec1702_3440_1_1657) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_4985 I A ec_h0 ec_h2 C n H h (ec1702_3440_1_2436 n ec1702_3440_1_1551 Bool.false (nat_lit 127) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec1702_3440_1_2381 n) (ec1702_3440_1_225 n) (ec1702_3440_1_1287 n) ec1702_3440_1_1008 ec1702_3440_1_1000 (ec1702_3440_1_2456 n (ec1702_3440_1_60 n) ec1702_3440_1_799 (nat_lit 6) (ec1702_3440_1_2403 n ec1702_3440_1_58 (ec1702_3440_1_60 n) ec1702_3440_1_756 (ec1702_3440_1_3583 n))) (ec1702_3440_1_2382 n ec1702_3440_1_189 (ec1702_3440_1_1287 n) (ec1702_3440_1_1260 n) (ec1702_3440_1_2405 n)) (ec1702_3440_1_898 n)))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5055 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → @LE.le.{0} Real Real.instLE ec1702_3440_1_465 (ec1702_3440_1_1353 n) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 13784) ec1702_3440_1_342 (ec1702_3440_1_2132 n) (Nat.add ec1702_3440_1_1570 ec1702_3440_1_1657) ec1702_3440_1_465 (ec1702_3440_1_1353 n) (Nat.mul (nat_lit 1275) ec1702_3440_1_622) (Nat.mul (nat_lit 64) ec1702_3440_1_960) (ec1702_3440_1_2433 n ec1702_3440_1_306 ec1702_3440_1_622 (nat_lit 1275) (ec1702_3440_1_2382 n (nat_lit 1) ec1702_3440_1_306 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 13784)) (ec1702_3440_1_3831 n))) (ec1702_3440_1_2456 n (ec1702_3440_1_1287 n) ec1702_3440_1_960 (nat_lit 64) (ec1702_3440_1_2403 n ec1702_3440_1_189 (ec1702_3440_1_1287 n) (ec1702_3440_1_1260 n) (ec1702_3440_1_2405 n))) (nat_lit 1) (@Eq.refl.{1} Bool Bool.true) Bool.false (ec1702_3440_1_5019 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5105 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_2910 n) (Nat.add ec1702_3440_1_717 ec1702_3440_1_1100) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec1702_3440_1_2910 n) ec1702_3440_1_465 (ec1702_3440_1_1353 n) ec1702_3440_1_717 ec1702_3440_1_1100 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec1702_3440_1_2910 n) ec1702_3440_1_306 ec1702_3440_1_522 (nat_lit 1275) (ec1702_3440_1_2904 n (nat_lit 1) ec1702_3440_1_306 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5612)) (ec1702_3440_1_4018 n))) (ec1702_3440_1_2916 n (ec1702_3440_1_1287 n) ec1702_3440_1_976 (nat_lit 64) (ec1702_3440_1_2909 n ec1702_3440_1_248 (ec1702_3440_1_1287 n) (ec1702_3440_1_1916 n) (ec1702_3440_1_2896 n))) (ec1702_3440_1_5055 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5110 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_2910 n) ec1702_3440_1_1584 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_2910 n) (Nat.add ec1702_3440_1_1560 ec1702_3440_1_1584) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec1702_3440_1_2910 n) ec1702_3440_1_1560 ec1702_3440_1_1584 Bool.false Bool.false (ec1702_3440_1_5105 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5168 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_2910 n) (Nat.add ec1702_3440_1_1560 ec1702_3440_1_1584) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_5110 I A ec_h0 ec_h2 C n H h (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec1702_3440_1_2910 n) ec1702_3440_1_1450 Bool.false (nat_lit 63) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec1702_3440_1_2910 n) (ec1702_3440_1_1373 n) (ec1702_3440_1_1309 n) ec1702_3440_1_702 ec1702_3440_1_1020 (ec1702_3440_1_2904 n ec1702_3440_1_151 (ec1702_3440_1_1373 n) ec1702_3440_1_850 (ec1702_3440_1_3800 n)) (ec1702_3440_1_2904 n ec1702_3440_1_248 (ec1702_3440_1_1287 n) (ec1702_3440_1_1916 n) (ec1702_3440_1_2896 n)) (ec1702_3440_1_1302 n)))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5189 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2066035336255469786904) ec1702_3440_1_1857 (ec1702_3440_1_4629 I A ec_h0 C n)) (ec1702_3440_1_1108 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_1857 ec1702_3440_1_1596) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4633 I A ec_h0 C n ec1702_3440_1_1596 (ec1702_3440_1_1108 I A C n) (ec1702_3440_1_4573 I A ec_h0 C n) (ec1702_3440_1_4998 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5224 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → @LE.le.{0} Real Real.instLE (ec1702_3440_1_1471 n) ec1702_3440_1_600 :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 5612) ec1702_3440_1_319 (ec1702_3440_1_2732 n) (Nat.add ec1702_3440_1_1560 ec1702_3440_1_1584) (ec1702_3440_1_1471 n) ec1702_3440_1_600 (Nat.mul (nat_lit 64) ec1702_3440_1_788) ec1702_3440_1_832 (ec1702_3440_1_2916 n (ec1702_3440_1_1373 n) ec1702_3440_1_788 (nat_lit 64) (ec1702_3440_1_2909 n ec1702_3440_1_151 (ec1702_3440_1_1373 n) ec1702_3440_1_850 (ec1702_3440_1_3800 n))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec1702_3440_1_2910 n) ec1702_3440_1_465 ec1702_3440_1_832 (ec1702_3440_1_2916 n ec1702_3440_1_306 ec1702_3440_1_541 (nat_lit 1275) (ec1702_3440_1_2909 n (nat_lit 1) ec1702_3440_1_306 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5612)) (ec1702_3440_1_4018 n)))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (ec1702_3440_1_5168 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5233 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29033985212416) ec1702_3440_1_1922 (ec1702_3440_1_4536 I A ec_h0 C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec1702_3440_1_3086 I A ec_h0 C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_1922 ec1702_3440_1_1463) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4542 I A ec_h0 C n ec1702_3440_1_1463 (ec1702_3440_1_3086 I A ec_h0 C n) (ec1702_3440_1_4188 I A ec_h0 C n) (ec1702_3440_1_5118 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5235 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4632 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec1702_3440_1_2708 I A C n) (ec1702_3440_1_3075 I A ec_h0 C n)) (Nat.add ec1702_3440_1_2832 ec1702_3440_1_2867) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4923 I A ec_h0 C n (ec1702_3440_1_4633 I A ec_h0 C n ec1702_3440_1_1806 (ec1702_3440_1_3075 I A ec_h0 C n) (ec1702_3440_1_4621 I A ec_h0 C n) (ec1702_3440_1_4634 I A ec_h0 C n))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5276 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_3138 n) (Nat.add ec1702_3440_1_1267 ec1702_3440_1_1011) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_3156 n (ec1702_3440_1_1471 n) ec1702_3440_1_600 ec1702_3440_1_1267 ec1702_3440_1_1011 (ec1702_3440_1_3146 n (ec1702_3440_1_1373 n) ec1702_3440_1_1189 (nat_lit 64) (ec1702_3440_1_3140 n ec1702_3440_1_387 (ec1702_3440_1_1373 n) ec1702_3440_1_2326 (ec1702_3440_1_3134 n))) (ec1702_3440_1_3146 n ec1702_3440_1_306 ec1702_3440_1_763 (nat_lit 1275) (ec1702_3440_1_3140 n (nat_lit 1) ec1702_3440_1_306 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 10476)) (ec1702_3440_1_4262 n))) (ec1702_3440_1_5224 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5277 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4632 I A ec_h0 C n) (ec1702_3440_1_331 I A C) ec1702_3440_1_2104 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4632 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec1702_3440_1_1108 I A C n) (ec1702_3440_1_331 I A C)) (Nat.add ec1702_3440_1_2756 ec1702_3440_1_2104) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4642 I A ec_h0 C n (ec1702_3440_1_1108 I A C n) (ec1702_3440_1_331 I A C) ec1702_3440_1_2756 ec1702_3440_1_2104 (ec1702_3440_1_5189 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5288 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_3138 n) ec1702_3440_1_1654 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_3138 n) (Nat.add ec1702_3440_1_1761 ec1702_3440_1_1654) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_3152 n ec1702_3440_1_1761 ec1702_3440_1_1654 Bool.false Bool.false (ec1702_3440_1_5276 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5306 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4543 I A ec_h0 C n) (ec1702_3440_1_1564 I A C (ec1702_3440_1_2644 I ec_h0 n)) ec1702_3440_1_3264 → @LE.le.{0} Real Real.instLE (ec1702_3440_1_3086 I A ec_h0 C n) (ec1702_3440_1_1564 I A C (ec1702_3440_1_2644 I ec_h0 n)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4543 I A ec_h0 C n) (Nat.add ec1702_3440_1_2713 ec1702_3440_1_3264) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4546 I A ec_h0 C n (ec1702_3440_1_3086 I A ec_h0 C n) (ec1702_3440_1_1564 I A C (ec1702_3440_1_2644 I ec_h0 n)) ec1702_3440_1_2713 ec1702_3440_1_3264 (ec1702_3440_1_5233 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5316 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29033985212416) ec1702_3440_1_1922 (ec1702_3440_1_4536 I A ec_h0 C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec1702_3440_1_502 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_1922 ec1702_3440_1_1382) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4542 I A ec_h0 C n ec1702_3440_1_1382 (ec1702_3440_1_502 I A C) (ec1702_3440_1_4130 I A ec_h0 C n) (ec1702_3440_1_5234 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5348 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2066035336255469786904) ec1702_3440_1_1857 (ec1702_3440_1_4629 I A ec_h0 C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec1702_3440_1_3462 I A ec_h0 C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_1857 ec1702_3440_1_1533) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4635 I A ec_h0 C n ec1702_3440_1_1533 (ec1702_3440_1_3462 I A ec_h0 C n) (ec1702_3440_1_4534 I A ec_h0 C n) (ec1702_3440_1_5188 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5349 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2066035336255469786904) ec1702_3440_1_1857 (ec1702_3440_1_4629 I A ec_h0 C n)) (ec1702_3440_1_3462 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_1857 ec1702_3440_1_1533) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4633 I A ec_h0 C n ec1702_3440_1_1533 (ec1702_3440_1_3462 I A ec_h0 C n) (ec1702_3440_1_4534 I A ec_h0 C n) (ec1702_3440_1_5188 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5351 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_3138 n) (Nat.add ec1702_3440_1_1761 ec1702_3440_1_1654) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_5288 I A ec_h0 ec_h2 C n H h (ec1702_3440_1_3153 n ec1702_3440_1_1514 Bool.false (nat_lit 1215) (ec1702_3440_1_3156 n ec1702_3440_1_1342 ec1702_3440_1_306 ec1702_3440_1_1096 ec1702_3440_1_723 (ec1702_3440_1_3140 n ec1702_3440_1_258 ec1702_3440_1_1342 ec1702_3440_1_1425 (ec1702_3440_1_3930 n)) (ec1702_3440_1_4341 n) ec1702_3440_1_2585))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5358 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_3138 n) ec1702_3440_1_1815 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_3138 n) (Nat.add ec1702_3440_1_2699 ec1702_3440_1_1815) (Bool.or Bool.false Bool.true) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_3152 n ec1702_3440_1_2699 ec1702_3440_1_1815 Bool.false Bool.true (ec1702_3440_1_5351 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5367 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4543 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 20) (ec1702_3440_1_502 I A C))) (Nat.mul (nat_lit 20) ec1702_3440_1_2661) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4548 I A ec_h0 C n (ec1702_3440_1_502 I A C) ec1702_3440_1_2661 (nat_lit 20) (ec1702_3440_1_5316 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5368 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4543 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec1702_3440_1_502 I A C)) (Nat.mul (nat_lit 3) ec1702_3440_1_2682) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4550 I A ec_h0 C n (ec1702_3440_1_502 I A C) ec1702_3440_1_2682 (nat_lit 3) (ec1702_3440_1_5317 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5378 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29033985212416) ec1702_3440_1_1922 (ec1702_3440_1_4536 I A ec_h0 C n)) (ec1702_3440_1_1495 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_1922 ec1702_3440_1_1321) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4545 I A ec_h0 C n ec1702_3440_1_1321 (ec1702_3440_1_1495 I A C) (ec1702_3440_1_4095 I A ec_h0 C n) (ec1702_3440_1_5315 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5418 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_3138 n) (Nat.add ec1702_3440_1_2699 ec1702_3440_1_1815) (Bool.or Bool.false Bool.true) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_5358 I A ec_h0 ec_h2 C n H h (ec1702_3440_1_3152 n ec1702_3440_1_1232 ec1702_3440_1_1149 Bool.false Bool.true (ec1702_3440_1_3153 n ec1702_3440_1_1087 Bool.false (nat_lit 63) (ec1702_3440_1_3156 n OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec1702_3440_1_493 (nat_lit 0) ec1702_3440_1_961 (ec1702_3440_1_3158 n) (ec1702_3440_1_3139 n ec1702_3440_1_29 ec1702_3440_1_493 ec1702_3440_1_809 (ec1702_3440_1_4133 n)) ec1702_3440_1_894)) (ec1702_3440_1_3153 n ec1702_3440_1_1003 Bool.true (nat_lit 58) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec1702_3440_1_3138 n) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec1702_3440_1_306 (nat_lit 0) ec1702_3440_1_723 (ec1702_3440_1_3158 n) (ec1702_3440_1_4341 n) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5423 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4543 I A ec_h0 C n) (ec1702_3440_1_1495 I A C) ec1702_3440_1_2632 → @Eq.{1} Real (ec1702_3440_1_1495 I A C) (ec1702_3440_1_853 I A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4543 I A ec_h0 C n) (Nat.add ec1702_3440_1_2719 ec1702_3440_1_2632) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4552 I A ec_h0 C n (ec1702_3440_1_853 I A C) (ec1702_3440_1_1495 I A C) ec1702_3440_1_2719 ec1702_3440_1_2632 (ec1702_3440_1_5367 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5428 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4632 I A ec_h0 C n) (ec1702_3440_1_3593 I A ec_h0 C n) ec1702_3440_1_3554 → @Eq.{1} Real (ec1702_3440_1_3462 I A ec_h0 C n) (ec1702_3440_1_3593 I A ec_h0 C n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4632 I A ec_h0 C n) (Nat.add ec1702_3440_1_2715 ec1702_3440_1_3554) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4641 I A ec_h0 C n (ec1702_3440_1_3462 I A ec_h0 C n) (ec1702_3440_1_3593 I A ec_h0 C n) ec1702_3440_1_2715 ec1702_3440_1_3554 (ec1702_3440_1_5348 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5437 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29033985212416) ec1702_3440_1_1922 (ec1702_3440_1_4536 I A ec_h0 C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec1702_3440_1_1494 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_1922 ec1702_3440_1_1258) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4542 I A ec_h0 C n ec1702_3440_1_1258 (ec1702_3440_1_1494 I A C) (ec1702_3440_1_4009 I ec_h0 n) (ec1702_3440_1_5376 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5439 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29033985212416) ec1702_3440_1_1922 (ec1702_3440_1_4536 I A ec_h0 C n)) (ec1702_3440_1_1494 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_1922 ec1702_3440_1_1258) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4545 I A ec_h0 C n ec1702_3440_1_1258 (ec1702_3440_1_1494 I A C) (ec1702_3440_1_4009 I ec_h0 n) (ec1702_3440_1_5376 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5452 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2066035336255469786904) ec1702_3440_1_1857 (ec1702_3440_1_4629 I A ec_h0 C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec1702_3440_1_1582 I A C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_1857 ec1702_3440_1_1444) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4635 I A ec_h0 C n ec1702_3440_1_1444 (ec1702_3440_1_1582 I A C n) (ec1702_3440_1_4530 I A ec_h0 C n) (ec1702_3440_1_5350 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5471 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → @LT.lt.{0} Real Real.instLT (ec1702_3440_1_2145 n) ec1702_3440_1_493 :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 10476) ec1702_3440_1_551 (ec1702_3440_1_3011 n) (Nat.add ec1702_3440_1_2699 ec1702_3440_1_1815) (ec1702_3440_1_2145 n) ec1702_3440_1_493 (Nat.add ec1702_3440_1_1214 ec1702_3440_1_1199) (ec1702_3440_1_651 ec1702_3440_1_29) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec1702_3440_1_3138 n) (ec1702_3440_1_1373 n) ec1702_3440_1_1372 ec1702_3440_1_1214 ec1702_3440_1_1199 (ec1702_3440_1_3139 n ec1702_3440_1_387 (ec1702_3440_1_1373 n) ec1702_3440_1_2326 (ec1702_3440_1_3134 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec1702_3440_1_3138 n) ec1702_3440_1_1342 ec1702_3440_1_1104 (nat_lit 19) (ec1702_3440_1_3139 n ec1702_3440_1_258 ec1702_3440_1_1342 ec1702_3440_1_1425 (ec1702_3440_1_3930 n)))) (ec1702_3440_1_3140 n ec1702_3440_1_29 ec1702_3440_1_493 ec1702_3440_1_809 (ec1702_3440_1_4133 n)) (nat_lit 63) (@Eq.refl.{1} Bool Bool.true) (ec1702_3440_1_5418 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5476 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → ec1702_3440_1_360 (ec1702_3440_1_1404 n) → False :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (ec1702_3440_1_360 (ec1702_3440_1_1404 n)) ec1702_3440_1_493 (ec1702_3440_1_2145 n) (ec1702_3440_1_218 (nat_lit 19) ec1702_3440_1_306 (ec1702_3440_1_1315 n) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule) (ec1702_3440_1_5471 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5478 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → @LT.lt.{0} Real Real.instLT (ec1702_3440_1_1404 n) ec1702_3440_1_306 :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_349 (ec1702_3440_1_1404 n) (ec1702_3440_1_5476 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5487 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4543 I A ec_h0 C n) (ec1702_3440_1_694 I A C) ec1702_3440_1_2721 → @Eq.{1} Real (ec1702_3440_1_1494 I A C) (ec1702_3440_1_694 I A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4543 I A ec_h0 C n) (Nat.add ec1702_3440_1_2556 ec1702_3440_1_2721) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4547 I A ec_h0 C n (ec1702_3440_1_1494 I A C) (ec1702_3440_1_694 I A C) ec1702_3440_1_2556 ec1702_3440_1_2721 (ec1702_3440_1_5437 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5489 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4543 I A ec_h0 C n) (ec1702_3440_1_2644 I ec_h0 n) ec1702_3440_1_2179 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4543 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec1702_3440_1_1494 I A C) (ec1702_3440_1_2644 I ec_h0 n)) (Nat.add ec1702_3440_1_2546 ec1702_3440_1_2179) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4551 I A ec_h0 C n (ec1702_3440_1_1494 I A C) (ec1702_3440_1_2644 I ec_h0 n) ec1702_3440_1_2546 ec1702_3440_1_2179 (ec1702_3440_1_5439 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5494 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29033985212416) ec1702_3440_1_1922 (ec1702_3440_1_4536 I A ec_h0 C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec1702_3440_1_440 I ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_1922 ec1702_3440_1_1210) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4542 I A ec_h0 C n ec1702_3440_1_1210 (ec1702_3440_1_440 I ec_h0) (ec1702_3440_1_3959 I ec_h0 n) (ec1702_3440_1_5438 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5495 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29033985212416) ec1702_3440_1_1922 (ec1702_3440_1_4536 I A ec_h0 C n)) (ec1702_3440_1_440 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_1922 ec1702_3440_1_1210) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4545 I A ec_h0 C n ec1702_3440_1_1210 (ec1702_3440_1_440 I ec_h0) (ec1702_3440_1_3959 I ec_h0 n) (ec1702_3440_1_5438 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5511 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4632 I A ec_h0 C n) (ec1702_3440_1_1397 I A C n) ec1702_3440_1_3312 → @Eq.{1} Real (ec1702_3440_1_1582 I A C n) (ec1702_3440_1_1397 I A C n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4632 I A ec_h0 C n) (Nat.add ec1702_3440_1_2666 ec1702_3440_1_3312) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4641 I A ec_h0 C n (ec1702_3440_1_1582 I A C n) (ec1702_3440_1_1397 I A C n) ec1702_3440_1_2666 ec1702_3440_1_3312 (ec1702_3440_1_5452 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5536 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4543 I A ec_h0 C n) (ec1702_3440_1_60 n) ec1702_3440_1_2745 → @LE.le.{0} Real Real.instLE (ec1702_3440_1_440 I ec_h0) (ec1702_3440_1_60 n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4543 I A ec_h0 C n) (Nat.add ec1702_3440_1_2497 ec1702_3440_1_2745) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4546 I A ec_h0 C n (ec1702_3440_1_440 I ec_h0) (ec1702_3440_1_60 n) ec1702_3440_1_2497 ec1702_3440_1_2745 (ec1702_3440_1_5494 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5550 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2066035336255469786904) ec1702_3440_1_1857 (ec1702_3440_1_4629 I A ec_h0 C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec1702_3440_1_1037 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_1857 ec1702_3440_1_1406) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4635 I A ec_h0 C n ec1702_3440_1_1406 (ec1702_3440_1_1037 n) (ec1702_3440_1_4522 I A ec_h0 C n) (ec1702_3440_1_5451 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5551 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2066035336255469786904) ec1702_3440_1_1857 (ec1702_3440_1_4629 I A ec_h0 C n)) (ec1702_3440_1_1037 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_1857 ec1702_3440_1_1406) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4633 I A ec_h0 C n ec1702_3440_1_1406 (ec1702_3440_1_1037 n) (ec1702_3440_1_4522 I A ec_h0 C n) (ec1702_3440_1_5451 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5616 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4632 I A ec_h0 C n) (ec1702_3440_1_444 n) ec1702_3440_1_2988 → @Eq.{1} Real (ec1702_3440_1_1037 n) (ec1702_3440_1_444 n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4632 I A ec_h0 C n) (Nat.add ec1702_3440_1_2635 ec1702_3440_1_2988) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4641 I A ec_h0 C n (ec1702_3440_1_1037 n) (ec1702_3440_1_444 n) ec1702_3440_1_2635 ec1702_3440_1_2988 (ec1702_3440_1_5550 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5644 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2066035336255469786904) ec1702_3440_1_1857 (ec1702_3440_1_4629 I A ec_h0 C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec1702_3440_1_3126 I A ec_h0 C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_1857 ec1702_3440_1_1305) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4635 I A ec_h0 C n ec1702_3440_1_1305 (ec1702_3440_1_3126 I A ec_h0 C) (ec1702_3440_1_4506 I A ec_h0 C n) (ec1702_3440_1_5552 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5646 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2066035336255469786904) ec1702_3440_1_1857 (ec1702_3440_1_4629 I A ec_h0 C n)) (ec1702_3440_1_3126 I A ec_h0 C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_1857 ec1702_3440_1_1305) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4633 I A ec_h0 C n ec1702_3440_1_1305 (ec1702_3440_1_3126 I A ec_h0 C) (ec1702_3440_1_4506 I A ec_h0 C n) (ec1702_3440_1_5552 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5695 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4632 I A ec_h0 C n) (ec1702_3440_1_2961 I A ec_h0 C) ec1702_3440_1_2809 → @Eq.{1} Real (ec1702_3440_1_3126 I A ec_h0 C) (ec1702_3440_1_2961 I A ec_h0 C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4632 I A ec_h0 C n) (Nat.add ec1702_3440_1_2553 ec1702_3440_1_2809) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4641 I A ec_h0 C n (ec1702_3440_1_3126 I A ec_h0 C) (ec1702_3440_1_2961 I A ec_h0 C) ec1702_3440_1_2553 ec1702_3440_1_2809 (ec1702_3440_1_5644 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5718 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2066035336255469786904) ec1702_3440_1_1857 (ec1702_3440_1_4629 I A ec_h0 C n)) (ec1702_3440_1_3466 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_1857 ec1702_3440_1_1273) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4633 I A ec_h0 C n ec1702_3440_1_1273 (ec1702_3440_1_3466 I A ec_h0 C n) (ec1702_3440_1_4455 I A ec_h0 C n) (ec1702_3440_1_5641 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5720 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2066035336255469786904) ec1702_3440_1_1857 (ec1702_3440_1_4629 I A ec_h0 C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec1702_3440_1_3466 I A ec_h0 C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_1857 ec1702_3440_1_1273) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4635 I A ec_h0 C n ec1702_3440_1_1273 (ec1702_3440_1_3466 I A ec_h0 C n) (ec1702_3440_1_4455 I A ec_h0 C n) (ec1702_3440_1_5641 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5770 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4632 I A ec_h0 C n) (ec1702_3440_1_3126 I A ec_h0 C) ec1702_3440_1_2561 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4632 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec1702_3440_1_3466 I A ec_h0 C n) (ec1702_3440_1_3126 I A ec_h0 C)) (Nat.add ec1702_3440_1_2501 ec1702_3440_1_2561) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4642 I A ec_h0 C n (ec1702_3440_1_3466 I A ec_h0 C n) (ec1702_3440_1_3126 I A ec_h0 C) ec1702_3440_1_2501 ec1702_3440_1_2561 (ec1702_3440_1_5718 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5771 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4632 I A ec_h0 C n) (ec1702_3440_1_3462 I A ec_h0 C n) ec1702_3440_1_2714 → @Eq.{1} Real (ec1702_3440_1_3466 I A ec_h0 C n) (ec1702_3440_1_3462 I A ec_h0 C n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4632 I A ec_h0 C n) (Nat.add ec1702_3440_1_2523 ec1702_3440_1_2714) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4641 I A ec_h0 C n (ec1702_3440_1_3466 I A ec_h0 C n) (ec1702_3440_1_3462 I A ec_h0 C n) ec1702_3440_1_2523 ec1702_3440_1_2714 (ec1702_3440_1_5720 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5783 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2066035336255469786904) ec1702_3440_1_1857 (ec1702_3440_1_4629 I A ec_h0 C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec1702_3440_1_2002 I A C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_1857 ec1702_3440_1_1201) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4635 I A ec_h0 C n ec1702_3440_1_1201 (ec1702_3440_1_2002 I A C n) (ec1702_3440_1_4440 I A ec_h0 C n) (ec1702_3440_1_5719 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5784 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2066035336255469786904) ec1702_3440_1_1857 (ec1702_3440_1_4629 I A ec_h0 C n)) (ec1702_3440_1_2002 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_1857 ec1702_3440_1_1201) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4633 I A ec_h0 C n ec1702_3440_1_1201 (ec1702_3440_1_2002 I A C n) (ec1702_3440_1_4440 I A ec_h0 C n) (ec1702_3440_1_5719 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5820 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4632 I A ec_h0 C n) (ec1702_3440_1_2043 I A C n) ec1702_3440_1_3414 → @Eq.{1} Real (ec1702_3440_1_2002 I A C n) (ec1702_3440_1_2043 I A C n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4632 I A ec_h0 C n) (Nat.add ec1702_3440_1_2391 ec1702_3440_1_3414) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4641 I A ec_h0 C n (ec1702_3440_1_2002 I A C n) (ec1702_3440_1_2043 I A C n) ec1702_3440_1_2391 ec1702_3440_1_3414 (ec1702_3440_1_5783 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5845 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2066035336255469786904) ec1702_3440_1_1857 (ec1702_3440_1_4629 I A ec_h0 C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec1702_3440_1_3842 I A ec_h0 C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_1857 ec1702_3440_1_1084) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4635 I A ec_h0 C n ec1702_3440_1_1084 (ec1702_3440_1_3842 I A ec_h0 C n) (ec1702_3440_1_4391 I A ec_h0 C n) (ec1702_3440_1_5782 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5867 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @Eq.{1} Real (ec1702_3440_1_3462 I A ec_h0 C n) (ec1702_3440_1_3593 I A ec_h0 C n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4632 I A ec_h0 C n) (Nat.add ec1702_3440_1_2715 ec1702_3440_1_3554) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5428 I A ec_h0 C n (ec1702_3440_1_5235 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5887 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4632 I A ec_h0 C n) (ec1702_3440_1_2002 I A C n) ec1702_3440_1_2425 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4632 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec1702_3440_1_3842 I A ec_h0 C n) (ec1702_3440_1_2002 I A C n)) (Nat.add ec1702_3440_1_2340 ec1702_3440_1_2425) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4642 I A ec_h0 C n (ec1702_3440_1_3842 I A ec_h0 C n) (ec1702_3440_1_2002 I A C n) ec1702_3440_1_2340 ec1702_3440_1_2425 (ec1702_3440_1_5844 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5890 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4632 I A ec_h0 C n) (ec1702_3440_1_3828 I A ec_h0 C n) ec1702_3440_1_3349 → @Eq.{1} Real (ec1702_3440_1_3842 I A ec_h0 C n) (ec1702_3440_1_3828 I A ec_h0 C n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4632 I A ec_h0 C n) (Nat.add ec1702_3440_1_2364 ec1702_3440_1_3349) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4641 I A ec_h0 C n (ec1702_3440_1_3842 I A ec_h0 C n) (ec1702_3440_1_3828 I A ec_h0 C n) ec1702_3440_1_2364 ec1702_3440_1_3349 (ec1702_3440_1_5845 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5893 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2066035336255469786904) ec1702_3440_1_1857 (ec1702_3440_1_4629 I A ec_h0 C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec1702_3440_1_3940 I A ec_h0 C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_1857 ec1702_3440_1_947) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4635 I A ec_h0 C n ec1702_3440_1_947 (ec1702_3440_1_3940 I A ec_h0 C n) (ec1702_3440_1_4149 I A ec_h0 C n) (ec1702_3440_1_5846 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5902 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @LE.le.{0} Real Real.instLE (ec1702_3440_1_440 I ec_h0) (ec1702_3440_1_60 n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4543 I A ec_h0 C n) (Nat.add ec1702_3440_1_2497 ec1702_3440_1_2745) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5536 I A ec_h0 C n (ec1702_3440_1_5117 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5921 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4632 I A ec_h0 C n) (Nat.add ec1702_3440_1_2715 ec1702_3440_1_3554) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5867 I A ec_h0 C n (ec1702_3440_1_1455 I A C (ec1702_3440_1_3196 I ec_h0 n) (ec1702_3440_1_3125 I ec_h0 n) (ec1702_3440_1_3462 I A ec_h0 C n) (ec1702_3440_1_3593 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec1702_3440_1_1672 I A C (ec1702_3440_1_3196 I ec_h0 n)) (ec1702_3440_1_3462 I A ec_h0 C n) (ec1702_3440_1_3542 I A ec_h0 C n) (ec1702_3440_1_1443 I A C (ec1702_3440_1_3196 I ec_h0 n) (ec1702_3440_1_1856 I A C) (ec1702_3440_1_3308 I ec_h0 n) (ec1702_3440_1_3542 I A ec_h0 C n) (ec1702_3440_1_1468 I A C) (ec1702_3440_1_3204 I ec_h0 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec1702_3440_1_3196 I ec_h0 n) (ec1702_3440_1_1856 I A C) ec1702_3440_1_306 (ec1702_3440_1_1856 I A C) (ec1702_3440_1_1893 I A C))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec1702_3440_1_3196 I ec_h0 n) (ec1702_3440_1_1412 I A C) (ec1702_3440_1_3308 I ec_h0 n) (ec1702_3440_1_1856 I A C) (ec1702_3440_1_3542 I A ec_h0 C n) (ec1702_3440_1_3204 I ec_h0 n) (ec1702_3440_1_1468 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec1702_3440_1_3196 I ec_h0 n) ec1702_3440_1_306 (ec1702_3440_1_1856 I A C) (ec1702_3440_1_1856 I A C) (ec1702_3440_1_1891 I A C)))) (ec1702_3440_1_2560 I A C n (ec1702_3440_1_2562 I ec_h0 n) (ec1702_3440_1_2708 I A C n) (ec1702_3440_1_3075 I A ec_h0 C n) (ec1702_3440_1_2739 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec1702_3440_1_3075 I A ec_h0 C n))) (ec1702_3440_1_3116 I ec_h0 n))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5937 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @Eq.{1} Real (ec1702_3440_1_1495 I A C) (ec1702_3440_1_853 I A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4543 I A ec_h0 C n) (Nat.add ec1702_3440_1_2719 ec1702_3440_1_2632) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5423 I A ec_h0 C n (ec1702_3440_1_5378 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5938 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4543 I A ec_h0 C n) (Nat.add ec1702_3440_1_2719 ec1702_3440_1_2632) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5937 I A ec_h0 C n (ec1702_3440_1_1244 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5954 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4632 I A ec_h0 C n) (ec1702_3440_1_3932 I A ec_h0 C n) ec1702_3440_1_3274 → @Eq.{1} Real (ec1702_3440_1_3940 I A ec_h0 C n) (ec1702_3440_1_3932 I A ec_h0 C n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4632 I A ec_h0 C n) (Nat.add ec1702_3440_1_2311 ec1702_3440_1_3274) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4641 I A ec_h0 C n (ec1702_3440_1_3940 I A ec_h0 C n) (ec1702_3440_1_3932 I A ec_h0 C n) ec1702_3440_1_2311 ec1702_3440_1_3274 (ec1702_3440_1_5893 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5969 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4632 I A ec_h0 C n) (Nat.mul (Nat.succ (nat_lit 135)) ec1702_3440_1_3793) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4640 I A ec_h0 C n ec1702_3440_1_3793 Bool.false (nat_lit 135) (ec1702_3440_1_5921 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5973 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4543 I A ec_h0 C n) (Nat.mul (Nat.succ (nat_lit 34359738367)) ec1702_3440_1_3433) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4549 I A ec_h0 C n ec1702_3440_1_3433 Bool.false (nat_lit 34359738367) (ec1702_3440_1_5938 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5974 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @Eq.{1} Real (ec1702_3440_1_3126 I A ec_h0 C) (ec1702_3440_1_2961 I A ec_h0 C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4632 I A ec_h0 C n) (Nat.add ec1702_3440_1_2553 ec1702_3440_1_2809) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5695 I A ec_h0 C n (ec1702_3440_1_4999 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5980 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @Eq.{1} Real (ec1702_3440_1_1494 I A C) (ec1702_3440_1_694 I A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4543 I A ec_h0 C n) (Nat.add ec1702_3440_1_2556 ec1702_3440_1_2721) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5487 I A ec_h0 C n (ec1702_3440_1_5368 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5981 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4543 I A ec_h0 C n) (Nat.add ec1702_3440_1_2556 ec1702_3440_1_2721) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5980 I A ec_h0 C n (ec1702_3440_1_1245 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5982 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4632 I A ec_h0 C n) (Nat.add ec1702_3440_1_2553 ec1702_3440_1_2809) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5974 I A ec_h0 C n (ec1702_3440_1_3926 I A ec_h0 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5994 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4543 I A ec_h0 C n) (Nat.add ec1702_3440_1_2497 ec1702_3440_1_2745) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_5902 I A ec_h0 C n (ec1702_3440_1_4702 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6002 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4543 I A ec_h0 C n) (Nat.mul (Nat.succ (nat_lit 34359738367)) ec1702_3440_1_3408) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4549 I A ec_h0 C n ec1702_3440_1_3408 Bool.false (nat_lit 34359738367) (ec1702_3440_1_5981 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6006 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4632 I A ec_h0 C n) ec1702_3440_1_3339 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4632 I A ec_h0 C n) (Nat.add ec1702_3440_1_3799 ec1702_3440_1_3339) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4637 I A ec_h0 C n ec1702_3440_1_3799 ec1702_3440_1_3339 Bool.false Bool.false (ec1702_3440_1_5969 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6009 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4632 I A ec_h0 C n) (Nat.mul (Nat.succ (nat_lit 135)) ec1702_3440_1_3453) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4640 I A ec_h0 C n ec1702_3440_1_3453 Bool.false (nat_lit 135) (ec1702_3440_1_5982 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6013 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4543 I A ec_h0 C n) (Nat.mul (Nat.succ (nat_lit 34359738367)) ec1702_3440_1_3410) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_4549 I A ec_h0 C n ec1702_3440_1_3410 Bool.false (nat_lit 34359738367) (ec1702_3440_1_5994 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6036 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2066035336255469786904) ec1702_3440_1_1857 (ec1702_3440_1_4629 I A ec_h0 C n)) n (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_1857 ec1702_3440_1_268) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4633 I A ec_h0 C n ec1702_3440_1_268 n (ec1702_3440_1_2784 I A C n) (ec1702_3440_1_6020 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6037 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4632 I A ec_h0 C n) ec1702_3440_1_4025 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4632 I A ec_h0 C n) (Nat.add ec1702_3440_1_3487 ec1702_3440_1_4025) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4637 I A ec_h0 C n ec1702_3440_1_3487 ec1702_3440_1_4025 Bool.false Bool.false (ec1702_3440_1_6009 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6062 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2066035336255469786904) ec1702_3440_1_1857 (ec1702_3440_1_4629 I A ec_h0 C n)) (ec1702_3440_1_2335 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_1857 ec1702_3440_1_87) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4633 I A ec_h0 C n ec1702_3440_1_87 (ec1702_3440_1_2335 I A C n) ec1702_3440_1_804 (ec1702_3440_1_6035 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6064 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2066035336255469786904) ec1702_3440_1_1857 (ec1702_3440_1_4629 I A ec_h0 C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec1702_3440_1_2335 I A C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_1857 ec1702_3440_1_87) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4635 I A ec_h0 C n ec1702_3440_1_87 (ec1702_3440_1_2335 I A C n) ec1702_3440_1_804 (ec1702_3440_1_6035 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6065 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4632 I A ec_h0 C n) ec1702_3440_1_306 ec1702_3440_1_1928 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4632 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add n ec1702_3440_1_306) (Nat.add ec1702_3440_1_2045 ec1702_3440_1_1928) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4642 I A ec_h0 C n n ec1702_3440_1_306 ec1702_3440_1_2045 ec1702_3440_1_1928 (ec1702_3440_1_6036 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6086 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4632 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec1702_3440_1_2335 I A C n))) (Nat.mul (nat_lit 8) ec1702_3440_1_2001) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4639 I A ec_h0 C n (ec1702_3440_1_2335 I A C n) ec1702_3440_1_2001 (nat_lit 8) (ec1702_3440_1_6064 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6093 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @Eq.{1} Real (ec1702_3440_1_3466 I A ec_h0 C n) (ec1702_3440_1_3462 I A ec_h0 C n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4632 I A ec_h0 C n) (Nat.add ec1702_3440_1_2523 ec1702_3440_1_2714) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5771 I A ec_h0 C n (ec1702_3440_1_5349 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6098 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4632 I A ec_h0 C n) (Nat.add ec1702_3440_1_2523 ec1702_3440_1_2714) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_6093 I A ec_h0 C n (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec1702_3440_1_3196 I ec_h0 n) (ec1702_3440_1_1429 I A C) (ec1702_3440_1_1412 I A C) (ec1702_3440_1_3466 I A ec_h0 C n) (ec1702_3440_1_3462 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec1702_3440_1_3466 I A ec_h0 C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec1702_3440_1_3462 I A ec_h0 C n)) (ec1702_3440_1_645 I A C))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6099 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4632 I A ec_h0 C n) (ec1702_3440_1_1420 I A C) ec1702_3440_1_2182 → @LT.lt.{0} Real Real.instLT (ec1702_3440_1_2378 I A C n) (ec1702_3440_1_1420 I A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4632 I A ec_h0 C n) (Nat.add ec1702_3440_1_2049 ec1702_3440_1_2182) Bool.true :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4638 I A ec_h0 C n (ec1702_3440_1_2378 I A C n) (ec1702_3440_1_1420 I A C) ec1702_3440_1_2049 ec1702_3440_1_2182 (ec1702_3440_1_6086 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6117 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4632 I A ec_h0 C n) (Nat.mul (Nat.succ (nat_lit 135)) ec1702_3440_1_3394) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4640 I A ec_h0 C n ec1702_3440_1_3394 Bool.false (nat_lit 135) (ec1702_3440_1_6098 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6141 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4632 I A ec_h0 C n) ec1702_3440_1_3692 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4632 I A ec_h0 C n) (Nat.add ec1702_3440_1_3423 ec1702_3440_1_3692) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4637 I A ec_h0 C n ec1702_3440_1_3423 ec1702_3440_1_3692 Bool.false Bool.false (ec1702_3440_1_6117 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6163 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @Eq.{1} Real (ec1702_3440_1_2708 I A C n) (ec1702_3440_1_2335 I A C n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4632 I A ec_h0 C n) (Nat.add ec1702_3440_1_2830 ec1702_3440_1_1983) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4915 I A ec_h0 C n (ec1702_3440_1_6062 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6166 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4632 I A ec_h0 C n) (Nat.add ec1702_3440_1_2830 ec1702_3440_1_1983) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_6163 I A ec_h0 C n (ec1702_3440_1_4124 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6176 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4632 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec1702_3440_1_3466 I A ec_h0 C n) (ec1702_3440_1_3126 I A ec_h0 C)) (Nat.add ec1702_3440_1_2501 ec1702_3440_1_2561) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5770 I A ec_h0 C n (ec1702_3440_1_5646 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6183 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4632 I A ec_h0 C n) (Nat.mul (Nat.succ (nat_lit 135)) ec1702_3440_1_3316) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4640 I A ec_h0 C n ec1702_3440_1_3316 Bool.false (nat_lit 135) (ec1702_3440_1_6166 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6240 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4632 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec1702_3440_1_3842 I A ec_h0 C n) (ec1702_3440_1_2002 I A C n)) (Nat.add ec1702_3440_1_2340 ec1702_3440_1_2425) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5887 I A ec_h0 C n (ec1702_3440_1_5784 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6366 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4632 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add n ec1702_3440_1_306) (Nat.add ec1702_3440_1_2045 ec1702_3440_1_1928) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_6065 I A ec_h0 C n (ec1702_3440_1_6084 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6368 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @Eq.{1} Real (ec1702_3440_1_3842 I A ec_h0 C n) (ec1702_3440_1_3828 I A ec_h0 C n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4632 I A ec_h0 C n) (Nat.add ec1702_3440_1_2364 ec1702_3440_1_3349) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5890 I A ec_h0 C n (ec1702_3440_1_6176 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6369 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4632 I A ec_h0 C n) (Nat.add ec1702_3440_1_2364 ec1702_3440_1_3349) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_6368 I A ec_h0 C n (ec1702_3440_1_3829 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6376 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4632 I A ec_h0 C n) (Nat.mul (Nat.succ (nat_lit 135)) ec1702_3440_1_3656) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4640 I A ec_h0 C n ec1702_3440_1_3656 Bool.false (nat_lit 135) (ec1702_3440_1_6369 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6391 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4632 I A ec_h0 C n) (Nat.add ec1702_3440_1_3799 ec1702_3440_1_3339) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_6006 I A ec_h0 C n (ec1702_3440_1_6183 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6406 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @Eq.{1} Real (ec1702_3440_1_3940 I A ec_h0 C n) (ec1702_3440_1_3932 I A ec_h0 C n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4632 I A ec_h0 C n) (Nat.add ec1702_3440_1_2311 ec1702_3440_1_3274) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5954 I A ec_h0 C n (ec1702_3440_1_6240 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6408 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4632 I A ec_h0 C n) (Nat.add ec1702_3440_1_2311 ec1702_3440_1_3274) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_6406 I A ec_h0 C n (ec1702_3440_1_3933 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6409 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4632 I A ec_h0 C n) (Nat.mul (Nat.succ (nat_lit 39)) ec1702_3440_1_3621) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4640 I A ec_h0 C n ec1702_3440_1_3621 Bool.false (nat_lit 39) (ec1702_3440_1_6408 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6415 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4632 I A ec_h0 C n) ec1702_3440_1_3670 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4632 I A ec_h0 C n) (Nat.add ec1702_3440_1_3630 ec1702_3440_1_3670) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4637 I A ec_h0 C n ec1702_3440_1_3630 ec1702_3440_1_3670 Bool.false Bool.false (ec1702_3440_1_6409 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6427 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @Eq.{1} Real (ec1702_3440_1_1037 n) (ec1702_3440_1_444 n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4632 I A ec_h0 C n) (Nat.add ec1702_3440_1_2635 ec1702_3440_1_2988) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5616 I A ec_h0 C n (ec1702_3440_1_6366 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6428 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4632 I A ec_h0 C n) (Nat.add ec1702_3440_1_2635 ec1702_3440_1_2988) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_6427 I A ec_h0 C n (ec1702_3440_1_459 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6430 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4632 I A ec_h0 C n) (Nat.mul (Nat.succ (nat_lit 39)) ec1702_3440_1_3559) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4640 I A ec_h0 C n ec1702_3440_1_3559 Bool.false (nat_lit 39) (ec1702_3440_1_6428 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6432 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4632 I A ec_h0 C n) ec1702_3440_1_3708 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4632 I A ec_h0 C n) (Nat.add ec1702_3440_1_3569 ec1702_3440_1_3708) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4637 I A ec_h0 C n ec1702_3440_1_3569 ec1702_3440_1_3708 Bool.false Bool.false (ec1702_3440_1_6430 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6487 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4632 I A ec_h0 C n) (Nat.add ec1702_3440_1_3630 ec1702_3440_1_3670) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_6415 I A ec_h0 C n (ec1702_3440_1_6376 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6489 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4632 I A ec_h0 C n) ec1702_3440_1_4198 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4632 I A ec_h0 C n) (Nat.add ec1702_3440_1_4038 ec1702_3440_1_4198) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4637 I A ec_h0 C n ec1702_3440_1_4038 ec1702_3440_1_4198 Bool.false Bool.false (ec1702_3440_1_6487 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6606 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16692) ec1702_3440_1_584 (ec1702_3440_1_3960 I A ec_h0 C n)) ec1702_3440_1_306 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_584 (nat_lit 1)) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4626 I A ec_h0 C n

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6614 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (k : Nat) (s : Bool) (n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4632 I A ec_h0 C n) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4632 I A ec_h0 C n) (Nat.mul (Nat.succ n_1) k) s :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4640 I A ec_h0 C n

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6631 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16692) ec1702_3440_1_584 (ec1702_3440_1_3960 I A ec_h0 C n) ec1702_3440_1_334 ec1702_3440_1_2324 :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4431 I A ec_h0 C n

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6641 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (k : Nat) (s : Bool) (n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4543 I A ec_h0 C n) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4543 I A ec_h0 C n) (Nat.mul (Nat.succ n_1) k) s :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4549 I A ec_h0 C n

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6654 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8756) ec1702_3440_1_619 (ec1702_3440_1_4293 I A ec_h0 C n)) ec1702_3440_1_306 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_619 (nat_lit 1)) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4691 I A ec_h0 C n

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6656 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4300 I A ec_h0 C n) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4300 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x) (Nat.mul n_1 k) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4303 I A ec_h0 C n

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6659 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4543 I A ec_h0 C n) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4543 I A ec_h0 C n) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4543 I A ec_h0 C n) (Nat.add k l) (Bool.or s t) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4554 I A ec_h0 C n

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6662 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16692) ec1702_3440_1_584 (ec1702_3440_1_3960 I A ec_h0 C n) ec1702_3440_1_243 ec1702_3440_1_1413 :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4520 I A ec_h0 C n

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6664 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8756) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8756) ec1702_3440_1_619 (ec1702_3440_1_4293 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8756) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8756) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8756) ec1702_3440_1_619 (ec1702_3440_1_4293 I A ec_h0 C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_619 d) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4301 I A ec_h0 C n

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_LabelLifts
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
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

variable {n r : ℝ} {u : LabelData I A}
local notation "s" => (C.m + 1 : ℕ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_782 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 68304) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 68304) ec23433_2402_1_290 (ec23433_2402_1_776 I A C n r ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 68304) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 68304) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 68304) ec23433_2402_1_290 (ec23433_2402_1_776 I A C n r ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23433_2402_1_290 d) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 68304) ec23433_2402_1_290 (ec23433_2402_1_776 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_783 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 68304) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 68304) ec23433_2402_1_290 (ec23433_2402_1_776 I A C n r ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 68304) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 68304) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 68304) ec23433_2402_1_290 (ec23433_2402_1_776 I A C n r ℓ) d t :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 68304) ec23433_2402_1_290 (ec23433_2402_1_776 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_785 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16528) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16528) ec23433_2402_1_289 (ec23433_2402_1_778 I A C n r ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16528) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16528) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16528) ec23433_2402_1_289 (ec23433_2402_1_778 I A C n r ℓ)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23433_2402_1_289 d) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 16528) ec23433_2402_1_289 (ec23433_2402_1_778 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_786 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 68304) ec23433_2402_1_290 (ec23433_2402_1_776 I A C n r ℓ) ec23433_2402_1_290 (ec23433_2402_1_776 I A C n r ℓ) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 68304) ec23433_2402_1_290 (ec23433_2402_1_776 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_788 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16528) ec23433_2402_1_289 (ec23433_2402_1_778 I A C n r ℓ) ec23433_2402_1_289 (ec23433_2402_1_778 I A C n r ℓ) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 16528) ec23433_2402_1_289 (ec23433_2402_1_778 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_792 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16528) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16528) ec23433_2402_1_289 (ec23433_2402_1_778 I A C n r ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16528) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16528) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16528) ec23433_2402_1_289 (ec23433_2402_1_778 I A C n r ℓ) d t :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 16528) ec23433_2402_1_289 (ec23433_2402_1_778 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_794 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 68304) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 68304) ec23433_2402_1_290 (ec23433_2402_1_776 I A C n r ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 68304) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 68304) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 68304) ec23433_2402_1_290 (ec23433_2402_1_776 I A C n r ℓ)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23433_2402_1_290 d) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 68304) ec23433_2402_1_290 (ec23433_2402_1_776 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_796 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16528) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16528) ec23433_2402_1_289 (ec23433_2402_1_778 I A C n r ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16528) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16528) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16528) ec23433_2402_1_289 (ec23433_2402_1_778 I A C n r ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23433_2402_1_289 d) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 16528) ec23433_2402_1_289 (ec23433_2402_1_778 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_797 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ k : Nat) («s» : Bool) (n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_789 I A C n r ℓ) k «s» → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_789 I A C n r ℓ) (Nat.mul (Nat.succ n_1) k) «s» :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec23433_2402_1_789 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_800 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23433_2402_1_789 I A C n r ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23433_2402_1_789 I A C n r ℓ) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_789 I A C n r ℓ) (Nat.add k l) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec23433_2402_1_789 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_801 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23433_2402_1_790 I A C n r ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23433_2402_1_790 I A C n r ℓ) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_790 I A C n r ℓ) (Nat.add k l) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec23433_2402_1_790 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_802 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) (x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23433_2402_1_789 I A C n r ℓ) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23433_2402_1_789 I A C n r ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x) (Nat.mul n_1 k) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec23433_2402_1_789 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_804 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23433_2402_1_789 I A C n r ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23433_2402_1_789 I A C n r ℓ) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_789 I A C n r ℓ) (Nat.add k l) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec23433_2402_1_789 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_807 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23433_2402_1_789 I A C n r ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23433_2402_1_789 I A C n r ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23433_2402_1_789 I A C n r ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec23433_2402_1_789 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_808 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23433_2402_1_789 I A C n r ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23433_2402_1_789 I A C n r ℓ) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_789 I A C n r ℓ) (Nat.add k l) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec23433_2402_1_789 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_809 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23433_2402_1_790 I A C n r ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23433_2402_1_790 I A C n r ℓ) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_790 I A C n r ℓ) (Nat.add k l) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec23433_2402_1_790 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_812 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ k : Nat) («s» : Bool) (n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_790 I A C n r ℓ) k «s» → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_790 I A C n r ℓ) (Nat.mul (Nat.succ n_1) k) «s» :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec23433_2402_1_790 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_816 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23433_2402_1_789 I A C n r ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23433_2402_1_789 I A C n r ℓ) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_789 I A C n r ℓ) (Nat.add k l) Bool.true :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec23433_2402_1_789 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_817 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) (x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23433_2402_1_789 I A C n r ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23433_2402_1_789 I A C n r ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x)) (Nat.mul n_1 k) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec23433_2402_1_789 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_822 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ k l : Nat) («s» t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_789 I A C n r ℓ) k «s» → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_789 I A C n r ℓ) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_789 I A C n r ℓ) (Nat.add k l) (Bool.or «s» t) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec23433_2402_1_789 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_851 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec23433_2402_1_236) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true n) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true ec23433_2402_1_236 n (ec23433_2402_1_137 I A ec_h0 ec_h2 C n r h) ec23433_2402_1_849

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_853 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true n) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec23433_2402_1_97 I A C)) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true n (ec23433_2402_1_97 I A C) (ec23433_2402_1_128 I A ec_h0 ec_h2 C n r h) (ec23433_2402_1_850 I A ec_h0 ec_h2 C n r h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_856 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16528) ec23433_2402_1_289 (ec23433_2402_1_778 I A C n r ℓ) ec23433_2402_1_275 (ec23433_2402_1_769 I A C n r ℓ) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_792 I A C n r ℓ ec23433_2402_1_275 ec23433_2402_1_46 (ec23433_2402_1_769 I A C n r ℓ) (ec23433_2402_1_788 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_857 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 68304) ec23433_2402_1_290 (ec23433_2402_1_776 I A C n r ℓ) ec23433_2402_1_276 (ec23433_2402_1_770 I A C n r ℓ) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_783 I A C n r ℓ ec23433_2402_1_276 ec23433_2402_1_46 (ec23433_2402_1_770 I A C n r ℓ) (ec23433_2402_1_786 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_860 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r → ∀ (ℓ : Nat), Nat.Prime ℓ → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec23433_2402_1_268 I A C) (ec23433_2402_1_192 r ℓ)) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ) ↦ (ec23433_2402_1_402 I A C r ℓ).1 ((ec23433_2402_1_227 I A C).1 (ec23433_2402_1_852 I A ec_h0 ec_h2 C n r h)) (ec23433_2402_1_693 I A ec_h0 ec_h2 C n r h ℓ hp)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_863 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r → ∀ (ℓ : Nat), Nat.Prime ℓ → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec23433_2402_1_268 I A C) (ec23433_2402_1_192 r ℓ))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec23433_2402_1_268 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec23433_2402_1_192 r ℓ))) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ) ↦ (ec23433_2402_1_409 I A C r ℓ).2.2.2.2.2.2.1 (ec23433_2402_1_860 I A ec_h0 ec_h2 C n r h ℓ hp)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_865 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (ℓ : Nat), Nat.Prime ℓ → Not (@Dvd.dvd.{0} Int Int.instDvd (@Nat.cast.{0} Int instNatCastInt ℓ) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.z I A C (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData.x I A u))) → @IsUnit.{0} (ZMod (ec23433_2402_1_307 I A C ℓ)) (ec23433_2402_1_659 I A C ℓ) (ec23433_2402_1_692 I A C u ℓ) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (ℓ : Nat) (hp : Nat.Prime ℓ) (he : Not (@Dvd.dvd.{0} Int Int.instDvd (@Nat.cast.{0} Int instNatCastInt ℓ) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.z I A C (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData.x I A u)))) ↦ @Eq.mpr.{0} (@IsUnit.{0} (ZMod (ec23433_2402_1_307 I A C ℓ)) (ec23433_2402_1_659 I A C ℓ) (ec23433_2402_1_692 I A C u ℓ)) (@IsCoprime.{0} Int Int.instCommSemiring (ec23433_2402_1_338 I A C ℓ) (ec23433_2402_1_121 I A C u)) (@id.{0} (@Eq.{1} Prop (@IsUnit.{0} (ZMod (ec23433_2402_1_307 I A C ℓ)) (ec23433_2402_1_659 I A C ℓ) (ec23433_2402_1_692 I A C u ℓ)) (@IsCoprime.{0} Int Int.instCommSemiring (ec23433_2402_1_338 I A C ℓ) (ec23433_2402_1_121 I A C u))) (@ec23433_2402_1_35 (@IsUnit.{0} (ZMod (ec23433_2402_1_307 I A C ℓ)) (ec23433_2402_1_659 I A C ℓ) (ec23433_2402_1_692 I A C u ℓ)) (@IsCoprime.{0} Int Int.instCommSemiring (ec23433_2402_1_338 I A C ℓ) (ec23433_2402_1_121 I A C u)) (fun (_a : Prop) ↦ _a) (@propext (@IsUnit.{0} (ZMod (ec23433_2402_1_307 I A C ℓ)) (ec23433_2402_1_659 I A C ℓ) (ec23433_2402_1_692 I A C u ℓ)) (@IsCoprime.{0} Int Int.instCommSemiring (ec23433_2402_1_338 I A C ℓ) (ec23433_2402_1_121 I A C u)) (ZMod.coe_int_isUnit_iff_isCoprime (ec23433_2402_1_121 I A C u) (ec23433_2402_1_307 I A C ℓ))))) (@Eq.mpr.{0} (@IsCoprime.{0} Int Int.instCommSemiring (ec23433_2402_1_338 I A C ℓ) (ec23433_2402_1_121 I A C u)) (@IsCoprime.{0} Int Int.instCommSemiring (ec23433_2402_1_424 I A C ℓ) (ec23433_2402_1_121 I A C u)) ((by (try delta instNatCastInt); exact (@ec23433_2402_1_29 (ec23433_2402_1_405 I A C ℓ) (ec23433_2402_1_424 I A C ℓ) (fun (_a : Int) ↦ @IsCoprime.{0} Int Int.instCommSemiring _a (ec23433_2402_1_121 I A C u)) (ec23433_2402_1_243 I A C ℓ)))) (@IsCoprime.pow_left.{0} Int ec23433_2402_1_31 (ec23433_2402_1_48 ℓ) (ec23433_2402_1_121 I A C u) (ec23433_2402_1_215 I A C) (@Iff.mpr (@IsCoprime.{0} Int ec23433_2402_1_31 (ec23433_2402_1_48 ℓ) (ec23433_2402_1_121 I A C u)) (Not (@Dvd.dvd.{0} Int (@semigroupDvd.{0} Int (@SemigroupWithZero.toSemigroup.{0} Int (@NonUnitalSemiring.toSemigroupWithZero.{0} Int (@NonUnitalCommSemiring.toNonUnitalSemiring.{0} Int (@NonUnitalCommRing.toNonUnitalCommSemiring.{0} Int (@CommRing.toNonUnitalCommRing.{0} Int Int.instCommRing)))))) (ec23433_2402_1_48 ℓ) (ec23433_2402_1_121 I A C u))) (@Prime.coprime_iff_not_dvd.{0} Int Int.instCommRing (@IsBezout.of_isPrincipalIdealRing.{0} Int (@CommSemiring.toSemiring.{0} Int ec23433_2402_1_31) (@EuclideanDomain.to_principal_ideal_domain.{0} Int Int.euclideanDomain)) Int.instIsDomain (ec23433_2402_1_48 ℓ) (ec23433_2402_1_121 I A C u) (@Iff.mp (Nat.Prime ℓ) (@Prime.{0} Int (@CommSemiring.toCommMonoidWithZero.{0} Int Int.instCommSemiring) (ec23433_2402_1_48 ℓ)) (@Nat.prime_iff_prime_int ℓ) hp)) he)))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_868 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16528) ec23433_2402_1_289 (ec23433_2402_1_778 I A C n r ℓ) ec23433_2402_1_262 (ec23433_2402_1_767 I A C n r ℓ) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_792 I A C n r ℓ ec23433_2402_1_262 ec23433_2402_1_44 (ec23433_2402_1_767 I A C n r ℓ) (ec23433_2402_1_856 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_869 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 68304) ec23433_2402_1_290 (ec23433_2402_1_776 I A C n r ℓ) ec23433_2402_1_259 (ec23433_2402_1_766 I A C n r ℓ) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_783 I A C n r ℓ ec23433_2402_1_259 ec23433_2402_1_44 (ec23433_2402_1_766 I A C n r ℓ) (ec23433_2402_1_857 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_872 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16528) ec23433_2402_1_289 (ec23433_2402_1_778 I A C n r ℓ) ec23433_2402_1_251 (ec23433_2402_1_761 I A C n r ℓ) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_792 I A C n r ℓ ec23433_2402_1_251 ec23433_2402_1_50 (ec23433_2402_1_761 I A C n r ℓ) (ec23433_2402_1_868 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_874 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 68304) ec23433_2402_1_290 (ec23433_2402_1_776 I A C n r ℓ) ec23433_2402_1_244 (ec23433_2402_1_762 I A C n r ℓ) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_783 I A C n r ℓ ec23433_2402_1_244 ec23433_2402_1_50 (ec23433_2402_1_762 I A C n r ℓ) (ec23433_2402_1_869 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_877 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16528) ec23433_2402_1_289 (ec23433_2402_1_778 I A C n r ℓ) ec23433_2402_1_234 (ec23433_2402_1_753 I A C r ℓ) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_792 I A C n r ℓ ec23433_2402_1_234 (ec23433_2402_1_11 n) (ec23433_2402_1_753 I A C r ℓ) (ec23433_2402_1_872 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_878 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 68304) ec23433_2402_1_290 (ec23433_2402_1_776 I A C n r ℓ) ec23433_2402_1_242 (ec23433_2402_1_755 I A C r ℓ) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_783 I A C n r ℓ ec23433_2402_1_242 (ec23433_2402_1_11 n) (ec23433_2402_1_755 I A C r ℓ) (ec23433_2402_1_874 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_881 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16528) ec23433_2402_1_289 (ec23433_2402_1_778 I A C n r ℓ) ec23433_2402_1_219 (ec23433_2402_1_748 I A C r ℓ) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_792 I A C n r ℓ ec23433_2402_1_219 ec23433_2402_1_247 (ec23433_2402_1_748 I A C r ℓ) (ec23433_2402_1_877 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_883 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 68304) ec23433_2402_1_290 (ec23433_2402_1_776 I A C n r ℓ) ec23433_2402_1_225 (ec23433_2402_1_746 I A C r ℓ) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_783 I A C n r ℓ ec23433_2402_1_225 ec23433_2402_1_247 (ec23433_2402_1_746 I A C r ℓ) (ec23433_2402_1_878 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_886 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16528) ec23433_2402_1_289 (ec23433_2402_1_778 I A C n r ℓ) ec23433_2402_1_206 (ec23433_2402_1_725 I A C r ℓ) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_792 I A C n r ℓ ec23433_2402_1_206 (ec23433_2402_1_287 I A C) (ec23433_2402_1_725 I A C r ℓ) (ec23433_2402_1_881 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_887 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 68304) ec23433_2402_1_290 (ec23433_2402_1_776 I A C n r ℓ) ec23433_2402_1_207 (ec23433_2402_1_729 I A C r ℓ) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_783 I A C n r ℓ ec23433_2402_1_207 (ec23433_2402_1_134 I A C) (ec23433_2402_1_729 I A C r ℓ) (ec23433_2402_1_883 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_888 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 68304) ec23433_2402_1_290 (ec23433_2402_1_776 I A C n r ℓ)) (ec23433_2402_1_134 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23433_2402_1_290 ec23433_2402_1_207) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_794 I A C n r ℓ ec23433_2402_1_207 (ec23433_2402_1_134 I A C) (ec23433_2402_1_729 I A C r ℓ) (ec23433_2402_1_883 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_890 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16528) ec23433_2402_1_289 (ec23433_2402_1_778 I A C n r ℓ) ec23433_2402_1_189 (ec23433_2402_1_697 I A C r ℓ) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_792 I A C n r ℓ ec23433_2402_1_189 (ec23433_2402_1_459 I A C r ℓ) (ec23433_2402_1_697 I A C r ℓ) (ec23433_2402_1_886 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_892 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 68304) ec23433_2402_1_290 (ec23433_2402_1_776 I A C n r ℓ) ec23433_2402_1_193 (ec23433_2402_1_719 I A C r ℓ) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_783 I A C n r ℓ ec23433_2402_1_193 (ec23433_2402_1_287 I A C) (ec23433_2402_1_719 I A C r ℓ) (ec23433_2402_1_887 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_896 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16528) ec23433_2402_1_289 (ec23433_2402_1_778 I A C n r ℓ) ec23433_2402_1_183 (ec23433_2402_1_669 I A C r ℓ) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_792 I A C n r ℓ ec23433_2402_1_183 (ec23433_2402_1_286 I A C) (ec23433_2402_1_669 I A C r ℓ) (ec23433_2402_1_890 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_898 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 68304) ec23433_2402_1_290 (ec23433_2402_1_776 I A C n r ℓ) ec23433_2402_1_163 (ec23433_2402_1_676 I A C r ℓ) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_783 I A C n r ℓ ec23433_2402_1_163 (ec23433_2402_1_459 I A C r ℓ) (ec23433_2402_1_676 I A C r ℓ) (ec23433_2402_1_892 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_899 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16528) ec23433_2402_1_289 (ec23433_2402_1_778 I A C n r ℓ) ec23433_2402_1_133 (ec23433_2402_1_561 I A C r ℓ) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_792 I A C n r ℓ ec23433_2402_1_133 (ec23433_2402_1_460 I A C r ℓ) (ec23433_2402_1_561 I A C r ℓ) (ec23433_2402_1_896 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_902 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 68304) ec23433_2402_1_290 (ec23433_2402_1_776 I A C n r ℓ) ec23433_2402_1_132 (ec23433_2402_1_664 I A C r ℓ) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_783 I A C n r ℓ ec23433_2402_1_132 (ec23433_2402_1_204 r ℓ) (ec23433_2402_1_664 I A C r ℓ) (ec23433_2402_1_898 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_904 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16528) ec23433_2402_1_289 (ec23433_2402_1_778 I A C n r ℓ) ec23433_2402_1_90 (ec23433_2402_1_525 r ℓ) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_792 I A C n r ℓ ec23433_2402_1_90 (ec23433_2402_1_134 I A C) (ec23433_2402_1_525 r ℓ) (ec23433_2402_1_899 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_907 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 68304) ec23433_2402_1_290 (ec23433_2402_1_776 I A C n r ℓ) ec23433_2402_1_103 (ec23433_2402_1_598 I A C r ℓ) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_783 I A C n r ℓ ec23433_2402_1_103 (ec23433_2402_1_284 I A C) (ec23433_2402_1_598 I A C r ℓ) (ec23433_2402_1_902 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_911 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 68304) ec23433_2402_1_290 (ec23433_2402_1_776 I A C n r ℓ) ec23433_2402_1_69 ec23433_2402_1_375 :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_783 I A C n r ℓ ec23433_2402_1_69 (ec23433_2402_1_458 I A C r ℓ) ec23433_2402_1_375 (ec23433_2402_1_907 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_920 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 68304) ec23433_2402_1_290 (ec23433_2402_1_776 I A C n r ℓ) ec23433_2402_1_0 ec23433_2402_1_155 :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_783 I A C n r ℓ ec23433_2402_1_0 ec23433_2402_1_253 ec23433_2402_1_155 (ec23433_2402_1_911 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_921 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 68304) ec23433_2402_1_290 (ec23433_2402_1_776 I A C n r ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec23433_2402_1_253) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23433_2402_1_290 ec23433_2402_1_0) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_782 I A C n r ℓ ec23433_2402_1_0 ec23433_2402_1_253 ec23433_2402_1_155 (ec23433_2402_1_911 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_926 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r → ∀ (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_789 I A C n r ℓ) (Nat.add ec23433_2402_1_449 ec23433_2402_1_482) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) ↦ ec23433_2402_1_800 I A C n r ℓ ec23433_2402_1_247 (ec23433_2402_1_11 n) ec23433_2402_1_449 ec23433_2402_1_482 (ec23433_2402_1_782 I A C n r ℓ ec23433_2402_1_225 ec23433_2402_1_247 (ec23433_2402_1_746 I A C r ℓ) (ec23433_2402_1_878 I A C n r ℓ)) (ec23433_2402_1_794 I A C n r ℓ ec23433_2402_1_242 (ec23433_2402_1_11 n) (ec23433_2402_1_755 I A C r ℓ) (ec23433_2402_1_874 I A C n r ℓ)) (ec23433_2402_1_851 I A ec_h0 ec_h2 C n r h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_931 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec23433_2402_1_83 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_789 I A C n r ℓ) (Nat.add (nat_lit 0) ec23433_2402_1_304) Bool.true :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_816 I A C n r ℓ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec23433_2402_1_83 (nat_lit 0) ec23433_2402_1_304 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec23433_2402_1_789 I A C n r ℓ)) (ec23433_2402_1_794 I A C n r ℓ (nat_lit 1) ec23433_2402_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 68304)) (ec23433_2402_1_920 I A C n r ℓ))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_932 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_789 I A C n r ℓ) (Nat.add (nat_lit 0) ec23433_2402_1_304) Bool.true :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_931 I A C n r ℓ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_938 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r → ∀ (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_789 I A C n r ℓ) (Nat.mul (Nat.succ (nat_lit 1279)) ec23433_2402_1_613) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) ↦ ec23433_2402_1_797 I A C n r ℓ ec23433_2402_1_613 Bool.false (nat_lit 1279) (ec23433_2402_1_926 I A ec_h0 ec_h2 C n r h ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_942 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_789 I A C n r ℓ) (Nat.mul (Nat.succ (nat_lit 4249)) ec23433_2402_1_320) Bool.true :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_797 I A C n r ℓ ec23433_2402_1_320 Bool.true (nat_lit 4249) (ec23433_2402_1_932 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_945 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r → ∀ (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_789 I A C n r ℓ) (Nat.add ec23433_2402_1_471 ec23433_2402_1_434) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) ↦ ec23433_2402_1_800 I A C n r ℓ (ec23433_2402_1_11 n) (ec23433_2402_1_134 I A C) ec23433_2402_1_471 ec23433_2402_1_434 (ec23433_2402_1_782 I A C n r ℓ ec23433_2402_1_242 (ec23433_2402_1_11 n) (ec23433_2402_1_755 I A C r ℓ) (ec23433_2402_1_874 I A C n r ℓ)) (ec23433_2402_1_888 I A C n r ℓ) (ec23433_2402_1_853 I A ec_h0 ec_h2 C n r h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_951 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r → ∀ (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_789 I A C n r ℓ) ec23433_2402_1_617 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_789 I A C n r ℓ) (Nat.add ec23433_2402_1_624 ec23433_2402_1_617) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) ↦ ec23433_2402_1_822 I A C n r ℓ ec23433_2402_1_624 ec23433_2402_1_617 Bool.false Bool.false (ec23433_2402_1_938 I A ec_h0 ec_h2 C n r h ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_954 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_789 I A C n r ℓ) ec23433_2402_1_546 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_789 I A C n r ℓ) (Nat.add ec23433_2402_1_355 ec23433_2402_1_546) (Bool.or Bool.true Bool.false) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_822 I A C n r ℓ ec23433_2402_1_355 ec23433_2402_1_546 Bool.true Bool.false (ec23433_2402_1_942 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_955 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r → ∀ (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_789 I A C n r ℓ) (Nat.mul (Nat.succ (nat_lit 1279)) ec23433_2402_1_604) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) ↦ ec23433_2402_1_797 I A C n r ℓ ec23433_2402_1_604 Bool.false (nat_lit 1279) (ec23433_2402_1_945 I A ec_h0 ec_h2 C n r h ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_960 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), @Eq.{1} Real ec23433_2402_1_44 ec23433_2402_1_253 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_789 I A C n r ℓ) (Nat.add ec23433_2402_1_319 ec23433_2402_1_502) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_804 I A C n r ℓ ec23433_2402_1_253 ec23433_2402_1_44 ec23433_2402_1_319 ec23433_2402_1_502 (ec23433_2402_1_921 I A C n r ℓ) (ec23433_2402_1_794 I A C n r ℓ ec23433_2402_1_259 ec23433_2402_1_44 (ec23433_2402_1_766 I A C n r ℓ) (ec23433_2402_1_857 I A C n r ℓ))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_961 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_789 I A C n r ℓ) (Nat.add ec23433_2402_1_319 ec23433_2402_1_502) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_960 I A C n r ℓ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_966 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), @LE.le.{0} Real Real.instLE ec23433_2402_1_256 ec23433_2402_1_89 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_789 I A C n r ℓ) (Nat.add ec23433_2402_1_348 ec23433_2402_1_521) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_800 I A C n r ℓ ec23433_2402_1_256 ec23433_2402_1_89 ec23433_2402_1_348 ec23433_2402_1_521 (ec23433_2402_1_817 I A C n r ℓ ec23433_2402_1_253 ec23433_2402_1_319 (nat_lit 594) (ec23433_2402_1_921 I A C n r ℓ)) (ec23433_2402_1_802 I A C n r ℓ ec23433_2402_1_46 ec23433_2402_1_516 (nat_lit 256) (ec23433_2402_1_794 I A C n r ℓ ec23433_2402_1_276 ec23433_2402_1_46 (ec23433_2402_1_770 I A C n r ℓ) (ec23433_2402_1_786 I A C n r ℓ)))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_967 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_789 I A C n r ℓ) (Nat.add ec23433_2402_1_348 ec23433_2402_1_521) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_966 I A C n r ℓ ec23433_2402_1_188

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_976 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_789 I A C n r ℓ) (Nat.mul (Nat.succ (nat_lit 1279)) ec23433_2402_1_576) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_797 I A C n r ℓ ec23433_2402_1_576 Bool.false (nat_lit 1279) (ec23433_2402_1_961 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_979 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_789 I A C n r ℓ) (Nat.mul (Nat.succ (nat_lit 4)) ec23433_2402_1_593) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_797 I A C n r ℓ ec23433_2402_1_593 Bool.false (nat_lit 4) (ec23433_2402_1_967 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_980 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), @Eq.{1} Real (ec23433_2402_1_287 I A C) (ec23433_2402_1_182 I A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_789 I A C n r ℓ) (Nat.add ec23433_2402_1_414 ec23433_2402_1_445) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_808 I A C n r ℓ (ec23433_2402_1_287 I A C) (ec23433_2402_1_182 I A C) ec23433_2402_1_414 ec23433_2402_1_445 (ec23433_2402_1_782 I A C n r ℓ ec23433_2402_1_193 (ec23433_2402_1_287 I A C) (ec23433_2402_1_719 I A C r ℓ) (ec23433_2402_1_887 I A C n r ℓ)) (ec23433_2402_1_802 I A C n r ℓ (ec23433_2402_1_134 I A C) ec23433_2402_1_434 (nat_lit 2) (ec23433_2402_1_888 I A C n r ℓ))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_981 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_789 I A C n r ℓ) (Nat.add ec23433_2402_1_414 ec23433_2402_1_445) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_980 I A C n r ℓ (ec23433_2402_1_230 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_988 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_789 I A C n r ℓ) ec23433_2402_1_605 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_789 I A C n r ℓ) (Nat.add ec23433_2402_1_586 ec23433_2402_1_605) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_822 I A C n r ℓ ec23433_2402_1_586 ec23433_2402_1_605 Bool.false Bool.false (ec23433_2402_1_976 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_989 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_789 I A C n r ℓ) (Nat.mul (Nat.succ (nat_lit 127)) ec23433_2402_1_590) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_797 I A C n r ℓ ec23433_2402_1_590 Bool.false (nat_lit 127) (ec23433_2402_1_981 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_999 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_789 I A C n r ℓ) ec23433_2402_1_628 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_789 I A C n r ℓ) (Nat.add ec23433_2402_1_599 ec23433_2402_1_628) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_822 I A C n r ℓ ec23433_2402_1_599 ec23433_2402_1_628 Bool.false Bool.false (ec23433_2402_1_989 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1002 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), @LE.le.{0} Real Real.instLE (ec23433_2402_1_460 I A C r ℓ) (ec23433_2402_1_459 I A C r ℓ) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_790 I A C n r ℓ) (Nat.add ec23433_2402_1_378 ec23433_2402_1_415) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_801 I A C n r ℓ (ec23433_2402_1_460 I A C r ℓ) (ec23433_2402_1_459 I A C r ℓ) ec23433_2402_1_378 ec23433_2402_1_415 (ec23433_2402_1_796 I A C n r ℓ ec23433_2402_1_133 (ec23433_2402_1_460 I A C r ℓ) (ec23433_2402_1_561 I A C r ℓ) (ec23433_2402_1_896 I A C n r ℓ)) (ec23433_2402_1_785 I A C n r ℓ ec23433_2402_1_189 (ec23433_2402_1_459 I A C r ℓ) (ec23433_2402_1_697 I A C r ℓ) (ec23433_2402_1_886 I A C n r ℓ))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1003 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23433_2402_1_789 I A C n r ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec23433_2402_1_287 I A C) (ec23433_2402_1_204 r ℓ)) (Nat.add ec23433_2402_1_418 ec23433_2402_1_386) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec23433_2402_1_789 I A C n r ℓ) (ec23433_2402_1_287 I A C) (ec23433_2402_1_204 r ℓ) ec23433_2402_1_418 ec23433_2402_1_386 (ec23433_2402_1_794 I A C n r ℓ ec23433_2402_1_193 (ec23433_2402_1_287 I A C) (ec23433_2402_1_719 I A C r ℓ) (ec23433_2402_1_887 I A C n r ℓ)) (ec23433_2402_1_794 I A C n r ℓ ec23433_2402_1_132 (ec23433_2402_1_204 r ℓ) (ec23433_2402_1_664 I A C r ℓ) (ec23433_2402_1_898 I A C n r ℓ))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1006 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23433_2402_1_790 I A C n r ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec23433_2402_1_287 I A C) (ec23433_2402_1_204 r ℓ)) (Nat.add ec23433_2402_1_432 ec23433_2402_1_350) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec23433_2402_1_790 I A C n r ℓ) (ec23433_2402_1_287 I A C) (ec23433_2402_1_204 r ℓ) ec23433_2402_1_432 ec23433_2402_1_350 (ec23433_2402_1_785 I A C n r ℓ ec23433_2402_1_206 (ec23433_2402_1_287 I A C) (ec23433_2402_1_725 I A C r ℓ) (ec23433_2402_1_881 I A C n r ℓ)) (ec23433_2402_1_785 I A C n r ℓ ec23433_2402_1_66 (ec23433_2402_1_204 r ℓ) ec23433_2402_1_381 (ec23433_2402_1_904 I A C n r ℓ))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1009 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), @Eq.{1} Real (ec23433_2402_1_284 I A C) (ec23433_2402_1_176 I A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_789 I A C n r ℓ) (Nat.add ec23433_2402_1_452 ec23433_2402_1_363) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_804 I A C n r ℓ (ec23433_2402_1_176 I A C) (ec23433_2402_1_284 I A C) ec23433_2402_1_452 ec23433_2402_1_363 (ec23433_2402_1_817 I A C n r ℓ (ec23433_2402_1_134 I A C) ec23433_2402_1_429 (nat_lit 12) (ec23433_2402_1_782 I A C n r ℓ ec23433_2402_1_207 (ec23433_2402_1_134 I A C) (ec23433_2402_1_729 I A C r ℓ) (ec23433_2402_1_883 I A C n r ℓ))) (ec23433_2402_1_794 I A C n r ℓ ec23433_2402_1_103 (ec23433_2402_1_284 I A C) (ec23433_2402_1_598 I A C r ℓ) (ec23433_2402_1_902 I A C n r ℓ))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1010 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_789 I A C n r ℓ) (Nat.add ec23433_2402_1_452 ec23433_2402_1_363) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_1009 I A C n r ℓ (ec23433_2402_1_231 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1013 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_789 I A C n r ℓ) (Nat.mul (Nat.succ (nat_lit 127)) ec23433_2402_1_573) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_797 I A C n r ℓ ec23433_2402_1_573 Bool.false (nat_lit 127) (ec23433_2402_1_1010 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1020 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_789 I A C n r ℓ) ec23433_2402_1_709 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_789 I A C n r ℓ) (Nat.add ec23433_2402_1_582 ec23433_2402_1_709) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_822 I A C n r ℓ ec23433_2402_1_582 ec23433_2402_1_709 Bool.false Bool.false (ec23433_2402_1_1013 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1022 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), @LT.lt.{0} Real Real.instLT (ec23433_2402_1_458 I A C r ℓ) (ec23433_2402_1_459 I A C r ℓ) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_789 I A C n r ℓ) (Nat.add ec23433_2402_1_340 ec23433_2402_1_399) Bool.true :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_816 I A C n r ℓ (ec23433_2402_1_458 I A C r ℓ) (ec23433_2402_1_459 I A C r ℓ) ec23433_2402_1_340 ec23433_2402_1_399 (ec23433_2402_1_782 I A C n r ℓ ec23433_2402_1_69 (ec23433_2402_1_458 I A C r ℓ) ec23433_2402_1_375 (ec23433_2402_1_907 I A C n r ℓ)) (ec23433_2402_1_794 I A C n r ℓ ec23433_2402_1_163 (ec23433_2402_1_459 I A C r ℓ) (ec23433_2402_1_676 I A C r ℓ) (ec23433_2402_1_892 I A C n r ℓ))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1023 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23433_2402_1_789 I A C n r ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec23433_2402_1_284 I A C) (ec23433_2402_1_204 r ℓ))) (Nat.add ec23433_2402_1_364 ec23433_2402_1_387) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_807 I A C n r ℓ (ec23433_2402_1_284 I A C) (ec23433_2402_1_204 r ℓ) ec23433_2402_1_364 ec23433_2402_1_387 (ec23433_2402_1_782 I A C n r ℓ ec23433_2402_1_103 (ec23433_2402_1_284 I A C) (ec23433_2402_1_598 I A C r ℓ) (ec23433_2402_1_902 I A C n r ℓ)) (ec23433_2402_1_782 I A C n r ℓ ec23433_2402_1_132 (ec23433_2402_1_204 r ℓ) (ec23433_2402_1_664 I A C r ℓ) (ec23433_2402_1_898 I A C n r ℓ))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1030 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23433_2402_1_789 I A C n r ℓ) (ec23433_2402_1_458 I A C r ℓ) ec23433_2402_1_347 → @Eq.{1} Real (ec23433_2402_1_458 I A C r ℓ) (ec23433_2402_1_419 I A C r ℓ) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_789 I A C n r ℓ) (Nat.add ec23433_2402_1_551 ec23433_2402_1_347) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_804 I A C n r ℓ (ec23433_2402_1_419 I A C r ℓ) (ec23433_2402_1_458 I A C r ℓ) ec23433_2402_1_551 ec23433_2402_1_347 (ec23433_2402_1_1023 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1046 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), @Eq.{1} Real ec23433_2402_1_253 ec23433_2402_1_83 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_789 I A C n r ℓ) (Nat.add ec23433_2402_1_301 ec23433_2402_1_322) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_804 I A C n r ℓ ec23433_2402_1_83 ec23433_2402_1_253 ec23433_2402_1_301 ec23433_2402_1_322 (ec23433_2402_1_782 I A C n r ℓ (nat_lit 1) ec23433_2402_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 68304)) (ec23433_2402_1_920 I A C n r ℓ)) (ec23433_2402_1_794 I A C n r ℓ ec23433_2402_1_0 ec23433_2402_1_253 ec23433_2402_1_155 (ec23433_2402_1_911 I A C n r ℓ))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1047 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_789 I A C n r ℓ) (Nat.add ec23433_2402_1_301 ec23433_2402_1_322) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_1046 I A C n r ℓ ec23433_2402_1_334

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1051 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_789 I A C n r ℓ) (Nat.mul (Nat.succ (nat_lit 4249)) ec23433_2402_1_540) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_797 I A C n r ℓ ec23433_2402_1_540 Bool.false (nat_lit 4249) (ec23433_2402_1_1047 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1056 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), @Eq.{1} Real (ec23433_2402_1_459 I A C r ℓ) (ec23433_2402_1_421 I A C r ℓ) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_790 I A C n r ℓ) (Nat.add ec23433_2402_1_408 ec23433_2402_1_564) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_809 I A C n r ℓ (ec23433_2402_1_459 I A C r ℓ) (ec23433_2402_1_421 I A C r ℓ) ec23433_2402_1_408 ec23433_2402_1_564 (ec23433_2402_1_796 I A C n r ℓ ec23433_2402_1_189 (ec23433_2402_1_459 I A C r ℓ) (ec23433_2402_1_697 I A C r ℓ) (ec23433_2402_1_886 I A C n r ℓ)) (ec23433_2402_1_1006 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1058 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), @Eq.{1} Real (ec23433_2402_1_459 I A C r ℓ) (ec23433_2402_1_421 I A C r ℓ) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_789 I A C n r ℓ) (Nat.add ec23433_2402_1_404 ec23433_2402_1_567) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_808 I A C n r ℓ (ec23433_2402_1_459 I A C r ℓ) (ec23433_2402_1_421 I A C r ℓ) ec23433_2402_1_404 ec23433_2402_1_567 (ec23433_2402_1_782 I A C n r ℓ ec23433_2402_1_163 (ec23433_2402_1_459 I A C r ℓ) (ec23433_2402_1_676 I A C r ℓ) (ec23433_2402_1_892 I A C n r ℓ)) (ec23433_2402_1_1003 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1062 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r → ∀ (ℓ : Nat), Nat.Prime ℓ → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_790 I A C n r ℓ) (Nat.add ec23433_2402_1_408 ec23433_2402_1_564) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ) ↦ ec23433_2402_1_1056 I A C n r ℓ (ec23433_2402_1_441 I A C r ℓ ((ec23433_2402_1_403 I A C r ℓ).1 ((ec23433_2402_1_228 I A C).1 (ec23433_2402_1_852 I A ec_h0 ec_h2 C n r h)) (ec23433_2402_1_693 I A ec_h0 ec_h2 C n r h ℓ hp)))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1063 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_789 I A C n r ℓ) (Nat.add ec23433_2402_1_599 ec23433_2402_1_628) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_999 I A C n r ℓ (ec23433_2402_1_797 I A C n r ℓ ec23433_2402_1_619 Bool.false (nat_lit 1279) (ec23433_2402_1_804 I A C n r ℓ ec23433_2402_1_50 ec23433_2402_1_247 ec23433_2402_1_488 ec23433_2402_1_444 (ec23433_2402_1_782 I A C n r ℓ ec23433_2402_1_244 ec23433_2402_1_50 (ec23433_2402_1_762 I A C n r ℓ) (ec23433_2402_1_869 I A C n r ℓ)) (ec23433_2402_1_794 I A C n r ℓ ec23433_2402_1_225 ec23433_2402_1_247 (ec23433_2402_1_746 I A C r ℓ) (ec23433_2402_1_878 I A C n r ℓ)) ec23433_2402_1_285))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1066 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r → ∀ (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_789 I A C n r ℓ) (Nat.add ec23433_2402_1_624 ec23433_2402_1_617) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) ↦ ec23433_2402_1_951 I A ec_h0 ec_h2 C n r h ℓ (ec23433_2402_1_955 I A ec_h0 ec_h2 C n r h ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1067 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r → ∀ (ℓ : Nat), Nat.Prime ℓ → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_790 I A C n r ℓ) (Nat.mul (Nat.succ (nat_lit 127)) ec23433_2402_1_652) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ) ↦ ec23433_2402_1_812 I A C n r ℓ ec23433_2402_1_652 Bool.false (nat_lit 127) (ec23433_2402_1_1062 I A ec_h0 ec_h2 C n r h ℓ hp)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1074 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r → ∀ (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_789 I A C n r ℓ) ec23433_2402_1_724 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_789 I A C n r ℓ) (Nat.add ec23433_2402_1_711 ec23433_2402_1_724) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) ↦ ec23433_2402_1_822 I A C n r ℓ ec23433_2402_1_711 ec23433_2402_1_724 Bool.false Bool.false (ec23433_2402_1_1066 I A ec_h0 ec_h2 C n r h ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1079 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), @Eq.{1} Real (ec23433_2402_1_458 I A C r ℓ) (ec23433_2402_1_419 I A C r ℓ) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_789 I A C n r ℓ) (Nat.add ec23433_2402_1_551 ec23433_2402_1_347) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_1030 I A C n r ℓ (ec23433_2402_1_794 I A C n r ℓ ec23433_2402_1_69 (ec23433_2402_1_458 I A C r ℓ) ec23433_2402_1_375 (ec23433_2402_1_907 I A C n r ℓ))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1082 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_789 I A C n r ℓ) (Nat.add ec23433_2402_1_586 ec23433_2402_1_605) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_988 I A C n r ℓ (ec23433_2402_1_979 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1091 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r → ∀ (ℓ : Nat), Nat.Prime ℓ → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_789 I A C n r ℓ) (Nat.add ec23433_2402_1_551 ec23433_2402_1_347) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ) ↦ ec23433_2402_1_1079 I A C n r ℓ (ec23433_2402_1_863 I A ec_h0 ec_h2 C n r h ℓ hp)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1094 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r → ∀ (ℓ : Nat), Nat.Prime ℓ → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_789 I A C n r ℓ) (Nat.mul (Nat.succ (nat_lit 127)) ec23433_2402_1_644) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ) ↦ ec23433_2402_1_797 I A C n r ℓ ec23433_2402_1_644 Bool.false (nat_lit 127) (ec23433_2402_1_1091 I A ec_h0 ec_h2 C n r h ℓ hp)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1099 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_789 I A C n r ℓ) (Nat.add ec23433_2402_1_355 ec23433_2402_1_546) (Bool.or Bool.true Bool.false) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_954 I A C n r ℓ (ec23433_2402_1_1051 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1105 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_789 I A C n r ℓ) (Nat.add ec23433_2402_1_691 ec23433_2402_1_700) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_822 I A C n r ℓ ec23433_2402_1_691 ec23433_2402_1_700 Bool.false Bool.false (ec23433_2402_1_797 I A C n r ℓ ec23433_2402_1_683 Bool.false (nat_lit 1279) (ec23433_2402_1_804 I A C n r ℓ ec23433_2402_1_177 ec23433_2402_1_50 ec23433_2402_1_642 ec23433_2402_1_493 (ec23433_2402_1_807 I A C n r ℓ ec23433_2402_1_86 ec23433_2402_1_46 ec23433_2402_1_508 ec23433_2402_1_513 (ec23433_2402_1_817 I A C n r ℓ ec23433_2402_1_44 ec23433_2402_1_500 (nat_lit 1) (ec23433_2402_1_782 I A C n r ℓ ec23433_2402_1_259 ec23433_2402_1_44 (ec23433_2402_1_766 I A C n r ℓ) (ec23433_2402_1_857 I A C n r ℓ))) (ec23433_2402_1_782 I A C n r ℓ ec23433_2402_1_276 ec23433_2402_1_46 (ec23433_2402_1_770 I A C n r ℓ) (ec23433_2402_1_786 I A C n r ℓ))) (ec23433_2402_1_794 I A C n r ℓ ec23433_2402_1_244 ec23433_2402_1_50 (ec23433_2402_1_762 I A C n r ℓ) (ec23433_2402_1_869 I A C n r ℓ)) ec23433_2402_1_187)) (ec23433_2402_1_1082 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1106 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_789 I A C n r ℓ) ec23433_2402_1_775 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_789 I A C n r ℓ) (Nat.add ec23433_2402_1_759 ec23433_2402_1_775) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_822 I A C n r ℓ ec23433_2402_1_759 ec23433_2402_1_775 Bool.false Bool.false (ec23433_2402_1_1105 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1107 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_789 I A C n r ℓ) (Nat.add ec23433_2402_1_582 ec23433_2402_1_709) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_1020 I A C n r ℓ (ec23433_2402_1_1063 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1131 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ k : Nat) («s» : Bool) (n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_789 I A C n r ℓ) k «s» → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_789 I A C n r ℓ) (Nat.mul (Nat.succ n_1) k) «s» :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_797 I A C n r ℓ

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1132 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ k l : Nat) («s» t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_789 I A C n r ℓ) k «s» → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_789 I A C n r ℓ) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_789 I A C n r ℓ) (Nat.add k l) (Bool.or «s» t) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_822 I A C n r ℓ

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1133 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (r : Real) (ℓ : Nat), Not (@LE.le.{0} Real Real.instLE (ec23433_2402_1_440 I A C r ℓ) (ec23433_2402_1_439 I A C r ℓ)) → @LT.lt.{0} Real Real.instLT (ec23433_2402_1_1130 I A C r ℓ) (ec23433_2402_1_1129 I A C r ℓ) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (r : Real) (ℓ : Nat) (h : Not (@LE.le.{0} Real Real.instLE (ec23433_2402_1_440 I A C r ℓ) (ec23433_2402_1_439 I A C r ℓ))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec23433_2402_1_1129 I A C r ℓ) (ec23433_2402_1_1130 I A C r ℓ) h

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1134 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r → ∀ (ℓ : Nat), Nat.Prime ℓ → Not (@LE.le.{0} Real Real.instLE (ec23433_2402_1_440 I A C r ℓ) (ec23433_2402_1_439 I A C r ℓ)) → False :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ) (h_1 : Not (@LE.le.{0} Real Real.instLE (ec23433_2402_1_440 I A C r ℓ) (ec23433_2402_1_439 I A C r ℓ))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 68304) ec23433_2402_1_290 (ec23433_2402_1_776 I A C n r ℓ) (Nat.add ec23433_2402_1_780 ec23433_2402_1_846) (ec23433_2402_1_1132 I A C n r ℓ ec23433_2402_1_780 ec23433_2402_1_846 Bool.true Bool.false (ec23433_2402_1_1132 I A C n r ℓ ec23433_2402_1_699 ec23433_2402_1_745 Bool.true Bool.false (ec23433_2402_1_1132 I A C n r ℓ ec23433_2402_1_558 ec23433_2402_1_632 Bool.true Bool.true (ec23433_2402_1_1131 I A C n r ℓ ec23433_2402_1_553 Bool.true (nat_lit 127) (ec23433_2402_1_1022 I A C n r ℓ (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.true (ec23433_2402_1_1130 I A C r ℓ) (ec23433_2402_1_1129 I A C r ℓ) (ec23433_2402_1_1133 I A C r ℓ h_1) (ec23433_2402_1_860 I A ec_h0 ec_h2 C n r h ℓ hp)))) (ec23433_2402_1_1099 I A C n r ℓ)) (ec23433_2402_1_1107 I A C n r ℓ)) (ec23433_2402_1_1106 I A C n r ℓ (ec23433_2402_1_1074 I A ec_h0 ec_h2 C n r h ℓ (ec23433_2402_1_1132 I A C n r ℓ ec23433_2402_1_657 ec23433_2402_1_645 Bool.false Bool.false (ec23433_2402_1_1131 I A C n r ℓ ec23433_2402_1_653 Bool.false (nat_lit 127) (ec23433_2402_1_1058 I A C n r ℓ (ec23433_2402_1_441 I A C r ℓ (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec23433_2402_1_1130 I A C r ℓ) (ec23433_2402_1_1129 I A C r ℓ) ((ec23433_2402_1_409 I A C r ℓ).1 (ec23433_2402_1_114 I A C ec23433_2402_1_76 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 6))).1 (ec23433_2402_1_212 r ℓ (ec23433_2402_1_693 I A ec_h0 ec_h2 C n r h ℓ hp))) (ec23433_2402_1_1133 I A C r ℓ h_1))))) (ec23433_2402_1_1094 I A ec_h0 ec_h2 C n r h ℓ hp))))) (@Eq.refl.{1} Bool Bool.true)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1135 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r → ∀ (ℓ : Nat), Nat.Prime ℓ → @LE.le.{0} Real Real.instLE (ec23433_2402_1_440 I A C r ℓ) (ec23433_2402_1_439 I A C r ℓ) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ) ↦ @Classical.byContradiction (@LE.le.{0} Real Real.instLE (ec23433_2402_1_440 I A C r ℓ) (ec23433_2402_1_439 I A C r ℓ)) (ec23433_2402_1_1134 I A ec_h0 ec_h2 C n r h ℓ hp)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1176 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ) (a : A), And (@Eq.{1} (ZMod (ec23433_2402_1_307 I A C ℓ)) (ec23433_2402_1_1174 I A C ℓ (@Classical.choose.{1} Int (fun (z : Int) ↦ And (@Eq.{1} (ZMod (ec23433_2402_1_307 I A C ℓ)) (ec23433_2402_1_1174 I A C ℓ z) (ec23433_2402_1_1175 I A C u ℓ a)) (OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (ec23433_2402_1_440 I A C r ℓ) z)) (ec23433_2402_1_1173 I A ec_h0 ec_h2 C n r h ℓ hp (ec23433_2402_1_1175 I A C u ℓ a)))) (ec23433_2402_1_1175 I A C u ℓ a)) (OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (ec23433_2402_1_440 I A C r ℓ) (@Classical.choose.{1} Int (fun (z : Int) ↦ And (@Eq.{1} (ZMod (ec23433_2402_1_307 I A C ℓ)) (ec23433_2402_1_1174 I A C ℓ z) (ec23433_2402_1_1175 I A C u ℓ a)) (OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (ec23433_2402_1_440 I A C r ℓ) z)) (ec23433_2402_1_1173 I A ec_h0 ec_h2 C n r h ℓ hp (ec23433_2402_1_1175 I A C u ℓ a)))) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ) (a : A) ↦ @Classical.choose_spec.{1} Int (fun (z : Int) ↦ And (@Eq.{1} (ZMod (ec23433_2402_1_307 I A C ℓ)) (ec23433_2402_1_1174 I A C ℓ z) (ec23433_2402_1_1175 I A C u ℓ a)) (OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (ec23433_2402_1_440 I A C r ℓ) z)) (ec23433_2402_1_1173 I A ec_h0 ec_h2 C n r h ℓ hp (ec23433_2402_1_1175 I A C u ℓ a))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1179 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ) (i : I), And (@Eq.{1} (ZMod (ec23433_2402_1_307 I A C ℓ)) (ec23433_2402_1_1177 I A C ℓ (@Classical.choose.{1} Int (fun (z : Int) ↦ And (@Eq.{1} (ZMod (ec23433_2402_1_307 I A C ℓ)) (ec23433_2402_1_1177 I A C ℓ z) (ec23433_2402_1_1178 I A C u ℓ i)) (OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (ec23433_2402_1_440 I A C r ℓ) z)) (ec23433_2402_1_1173 I A ec_h0 ec_h2 C n r h ℓ hp (ec23433_2402_1_1178 I A C u ℓ i)))) (ec23433_2402_1_1178 I A C u ℓ i)) (OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (ec23433_2402_1_440 I A C r ℓ) (@Classical.choose.{1} Int (fun (z : Int) ↦ And (@Eq.{1} (ZMod (ec23433_2402_1_307 I A C ℓ)) (ec23433_2402_1_1177 I A C ℓ z) (ec23433_2402_1_1178 I A C u ℓ i)) (OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (ec23433_2402_1_440 I A C r ℓ) z)) (ec23433_2402_1_1173 I A ec_h0 ec_h2 C n r h ℓ hp (ec23433_2402_1_1178 I A C u ℓ i)))) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ) (i : I) ↦ @Classical.choose_spec.{1} Int (fun (z : Int) ↦ And (@Eq.{1} (ZMod (ec23433_2402_1_307 I A C ℓ)) (ec23433_2402_1_1177 I A C ℓ z) (ec23433_2402_1_1178 I A C u ℓ i)) (OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (ec23433_2402_1_440 I A C r ℓ) z)) (ec23433_2402_1_1173 I A ec_h0 ec_h2 C n r h ℓ hp (ec23433_2402_1_1178 I A C u ℓ i))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1189 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ) {a₂ : Int} (f : Int → Prop), @Eq.{1} Int (ec23433_2402_1_1188 I A ec_h0 ec_h2 C n r u h ℓ hp) a₂ → @Eq.{1} Prop (f (ec23433_2402_1_1188 I A ec_h0 ec_h2 C n r u h ℓ hp)) (f a₂) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ) ↦ @ec23433_2402_1_29 (ec23433_2402_1_1188 I A ec_h0 ec_h2 C n r u h ℓ hp)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1191 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ) (f : Int → Prop), @Eq.{1} Int (ec23433_2402_1_1188 I A ec_h0 ec_h2 C n r u h ℓ hp) ec23433_2402_1_70 → @Eq.{1} Prop (f (ec23433_2402_1_1188 I A ec_h0 ec_h2 C n r u h ℓ hp)) (f ec23433_2402_1_70) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ) ↦ @ec23433_2402_1_1189 I A ec_h0 ec_h2 C n r u h ℓ hp ec23433_2402_1_70

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1192 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ) {x' : I → Int}, (∀ (i : I), @Eq.{1} (ZMod (ec23433_2402_1_307 I A C ℓ)) (@Int.cast.{0} (ZMod (ec23433_2402_1_307 I A C ℓ)) (@AddGroupWithOne.toIntCast.{0} (ZMod (ec23433_2402_1_307 I A C ℓ)) (@Ring.toAddGroupWithOne.{0} (ZMod (ec23433_2402_1_307 I A C ℓ)) (@CommRing.toRing.{0} (ZMod (ec23433_2402_1_307 I A C ℓ)) (ec23433_2402_1_309 I A C ℓ)))) (ec23433_2402_1_1182 I A ec_h0 ec_h2 C n r u h ℓ hp i)) (@Int.cast.{0} (ZMod (ec23433_2402_1_307 I A C ℓ)) (@AddGroupWithOne.toIntCast.{0} (ZMod (ec23433_2402_1_307 I A C ℓ)) (@Ring.toAddGroupWithOne.{0} (ZMod (ec23433_2402_1_307 I A C ℓ)) (@CommRing.toRing.{0} (ZMod (ec23433_2402_1_307 I A C ℓ)) (ec23433_2402_1_309 I A C ℓ)))) (x' i))) → ∀ (p : @MvPolynomial.{0, 0} I Int Int.instCommSemiring), @Eq.{1} (ZMod (ec23433_2402_1_307 I A C ℓ)) (@Int.cast.{0} (ZMod (ec23433_2402_1_307 I A C ℓ)) (@AddGroupWithOne.toIntCast.{0} (ZMod (ec23433_2402_1_307 I A C ℓ)) (@Ring.toAddGroupWithOne.{0} (ZMod (ec23433_2402_1_307 I A C ℓ)) (@CommRing.toRing.{0} (ZMod (ec23433_2402_1_307 I A C ℓ)) (ec23433_2402_1_309 I A C ℓ)))) (@DFunLike.coe.{1, 1, 1} (@RingHom.{0, 0} (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) Int (@AddMonoidAlgebra.nonAssocSemiring.{0, 0} Int (@Finsupp.{0, 0} I Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} Int Int.instCommSemiring) (@Finsupp.instAddZeroClass.{0, 0} I Nat (@AddMonoid.toAddZeroClass.{0} Nat Nat.instAddMonoid))) (@Semiring.toNonAssocSemiring.{0} Int (@CommSemiring.toSemiring.{0} Int Int.instCommSemiring))) (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) (fun (x : @MvPolynomial.{0, 0} I Int Int.instCommSemiring) ↦ Int) (@RingHom.instFunLike.{0, 0} (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) Int (@AddMonoidAlgebra.nonAssocSemiring.{0, 0} Int (@Finsupp.{0, 0} I Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} Int Int.instCommSemiring) (@Finsupp.instAddZeroClass.{0, 0} I Nat (@AddMonoid.toAddZeroClass.{0} Nat Nat.instAddMonoid))) (@Semiring.toNonAssocSemiring.{0} Int (@CommSemiring.toSemiring.{0} Int Int.instCommSemiring))) (@MvPolynomial.eval.{0, 0} Int I Int.instCommSemiring (ec23433_2402_1_1182 I A ec_h0 ec_h2 C n r u h ℓ hp)) p)) (@Int.cast.{0} (ZMod (ec23433_2402_1_307 I A C ℓ)) (@AddGroupWithOne.toIntCast.{0} (ZMod (ec23433_2402_1_307 I A C ℓ)) (@Ring.toAddGroupWithOne.{0} (ZMod (ec23433_2402_1_307 I A C ℓ)) (@CommRing.toRing.{0} (ZMod (ec23433_2402_1_307 I A C ℓ)) (ec23433_2402_1_309 I A C ℓ)))) (@DFunLike.coe.{1, 1, 1} (@RingHom.{0, 0} (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) Int (@AddMonoidAlgebra.nonAssocSemiring.{0, 0} Int (@Finsupp.{0, 0} I Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} Int Int.instCommSemiring) (@Finsupp.instAddZeroClass.{0, 0} I Nat (@AddMonoid.toAddZeroClass.{0} Nat Nat.instAddMonoid))) (@Semiring.toNonAssocSemiring.{0} Int (@CommSemiring.toSemiring.{0} Int Int.instCommSemiring))) (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) (fun (x : @MvPolynomial.{0, 0} I Int Int.instCommSemiring) ↦ Int) (@RingHom.instFunLike.{0, 0} (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) Int (@AddMonoidAlgebra.nonAssocSemiring.{0, 0} Int (@Finsupp.{0, 0} I Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} Int Int.instCommSemiring) (@Finsupp.instAddZeroClass.{0, 0} I Nat (@AddMonoid.toAddZeroClass.{0} Nat Nat.instAddMonoid))) (@Semiring.toNonAssocSemiring.{0} Int (@CommSemiring.toSemiring.{0} Int Int.instCommSemiring))) (@MvPolynomial.eval.{0, 0} Int I Int.instCommSemiring x') p)) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.eval_congr I (ZMod (ec23433_2402_1_307 I A C ℓ)) (ec23433_2402_1_309 I A C ℓ) (ec23433_2402_1_1182 I A ec_h0 ec_h2 C n r u h ℓ hp)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1193 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ), (∀ (i : I), @Eq.{1} (ZMod (ec23433_2402_1_307 I A C ℓ)) (@Int.cast.{0} (ZMod (ec23433_2402_1_307 I A C ℓ)) (@AddGroupWithOne.toIntCast.{0} (ZMod (ec23433_2402_1_307 I A C ℓ)) (@Ring.toAddGroupWithOne.{0} (ZMod (ec23433_2402_1_307 I A C ℓ)) (@CommRing.toRing.{0} (ZMod (ec23433_2402_1_307 I A C ℓ)) (ec23433_2402_1_309 I A C ℓ)))) (ec23433_2402_1_1182 I A ec_h0 ec_h2 C n r u h ℓ hp i)) (@Int.cast.{0} (ZMod (ec23433_2402_1_307 I A C ℓ)) (@AddGroupWithOne.toIntCast.{0} (ZMod (ec23433_2402_1_307 I A C ℓ)) (@Ring.toAddGroupWithOne.{0} (ZMod (ec23433_2402_1_307 I A C ℓ)) (@CommRing.toRing.{0} (ZMod (ec23433_2402_1_307 I A C ℓ)) (ec23433_2402_1_309 I A C ℓ)))) (ec23433_2402_1_52 I A u i))) → ∀ (p : @MvPolynomial.{0, 0} I Int Int.instCommSemiring), @Eq.{1} (ZMod (ec23433_2402_1_307 I A C ℓ)) (@Int.cast.{0} (ZMod (ec23433_2402_1_307 I A C ℓ)) (@AddGroupWithOne.toIntCast.{0} (ZMod (ec23433_2402_1_307 I A C ℓ)) (@Ring.toAddGroupWithOne.{0} (ZMod (ec23433_2402_1_307 I A C ℓ)) (@CommRing.toRing.{0} (ZMod (ec23433_2402_1_307 I A C ℓ)) (ec23433_2402_1_309 I A C ℓ)))) (@DFunLike.coe.{1, 1, 1} (@RingHom.{0, 0} (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) Int (@AddMonoidAlgebra.nonAssocSemiring.{0, 0} Int (@Finsupp.{0, 0} I Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} Int Int.instCommSemiring) (@Finsupp.instAddZeroClass.{0, 0} I Nat (@AddMonoid.toAddZeroClass.{0} Nat Nat.instAddMonoid))) (@Semiring.toNonAssocSemiring.{0} Int (@CommSemiring.toSemiring.{0} Int Int.instCommSemiring))) (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) (fun (x : @MvPolynomial.{0, 0} I Int Int.instCommSemiring) ↦ Int) (@RingHom.instFunLike.{0, 0} (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) Int (@AddMonoidAlgebra.nonAssocSemiring.{0, 0} Int (@Finsupp.{0, 0} I Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} Int Int.instCommSemiring) (@Finsupp.instAddZeroClass.{0, 0} I Nat (@AddMonoid.toAddZeroClass.{0} Nat Nat.instAddMonoid))) (@Semiring.toNonAssocSemiring.{0} Int (@CommSemiring.toSemiring.{0} Int Int.instCommSemiring))) (@MvPolynomial.eval.{0, 0} Int I Int.instCommSemiring (ec23433_2402_1_1182 I A ec_h0 ec_h2 C n r u h ℓ hp)) p)) (@Int.cast.{0} (ZMod (ec23433_2402_1_307 I A C ℓ)) (@AddGroupWithOne.toIntCast.{0} (ZMod (ec23433_2402_1_307 I A C ℓ)) (@Ring.toAddGroupWithOne.{0} (ZMod (ec23433_2402_1_307 I A C ℓ)) (@CommRing.toRing.{0} (ZMod (ec23433_2402_1_307 I A C ℓ)) (ec23433_2402_1_309 I A C ℓ)))) (@DFunLike.coe.{1, 1, 1} (@RingHom.{0, 0} (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) Int (@AddMonoidAlgebra.nonAssocSemiring.{0, 0} Int (@Finsupp.{0, 0} I Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} Int Int.instCommSemiring) (@Finsupp.instAddZeroClass.{0, 0} I Nat (@AddMonoid.toAddZeroClass.{0} Nat Nat.instAddMonoid))) (@Semiring.toNonAssocSemiring.{0} Int (@CommSemiring.toSemiring.{0} Int Int.instCommSemiring))) (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) (fun (x : @MvPolynomial.{0, 0} I Int Int.instCommSemiring) ↦ Int) (@RingHom.instFunLike.{0, 0} (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) Int (@AddMonoidAlgebra.nonAssocSemiring.{0, 0} Int (@Finsupp.{0, 0} I Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} Int Int.instCommSemiring) (@Finsupp.instAddZeroClass.{0, 0} I Nat (@AddMonoid.toAddZeroClass.{0} Nat Nat.instAddMonoid))) (@Semiring.toNonAssocSemiring.{0} Int (@CommSemiring.toSemiring.{0} Int Int.instCommSemiring))) (@MvPolynomial.eval.{0, 0} Int I Int.instCommSemiring (ec23433_2402_1_52 I A u)) p)) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ) ↦ @ec23433_2402_1_1192 I A ec_h0 ec_h2 C n r u h ℓ hp (ec23433_2402_1_52 I A u)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1195 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ) {b : Int}, OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (ec23433_2402_1_437 I A C r ℓ) (ec23433_2402_1_1188 I A ec_h0 ec_h2 C n r u h ℓ hp) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (ec23433_2402_1_440 I A C r ℓ) b → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (ec23433_2402_1_437 I A C r ℓ) (ec23433_2402_1_440 I A C r ℓ)) (@HMul.hMul.{0, 0, 0} Int Int Int (@instHMul.{0} Int Int.instMul) (ec23433_2402_1_1188 I A ec_h0 ec_h2 C n r u h ℓ hp) b) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ) ↦ @ec23433_2402_1_596 I A C r ℓ (ec23433_2402_1_1188 I A ec_h0 ec_h2 C n r u h ℓ hp)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1196 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ) (n_1 : Int), @Eq.{1} (ZMod (ec23433_2402_1_307 I A C ℓ)) (@Int.cast.{0} (ZMod (ec23433_2402_1_307 I A C ℓ)) (@AddGroupWithOne.toIntCast.{0} (ZMod (ec23433_2402_1_307 I A C ℓ)) (@AddCommGroupWithOne.toAddGroupWithOne.{0} (ZMod (ec23433_2402_1_307 I A C ℓ)) (@NonAssocRing.toAddCommGroupWithOne.{0} (ZMod (ec23433_2402_1_307 I A C ℓ)) (ec23433_2402_1_608 I A C ℓ)))) (@HMul.hMul.{0, 0, 0} Int Int Int (@instHMul.{0} Int Int.instMul) (ec23433_2402_1_1188 I A ec_h0 ec_h2 C n r u h ℓ hp) n_1)) (@HMul.hMul.{0, 0, 0} (ZMod (ec23433_2402_1_307 I A C ℓ)) (ZMod (ec23433_2402_1_307 I A C ℓ)) (ZMod (ec23433_2402_1_307 I A C ℓ)) (@instHMul.{0} (ZMod (ec23433_2402_1_307 I A C ℓ)) (@Distrib.toMul.{0} (ZMod (ec23433_2402_1_307 I A C ℓ)) (@NonUnitalNonAssocSemiring.toDistrib.{0} (ZMod (ec23433_2402_1_307 I A C ℓ)) (@NonUnitalNonAssocRing.toNonUnitalNonAssocSemiring.{0} (ZMod (ec23433_2402_1_307 I A C ℓ)) (@NonAssocRing.toNonUnitalNonAssocRing.{0} (ZMod (ec23433_2402_1_307 I A C ℓ)) (ec23433_2402_1_608 I A C ℓ)))))) (@Int.cast.{0} (ZMod (ec23433_2402_1_307 I A C ℓ)) (@AddGroupWithOne.toIntCast.{0} (ZMod (ec23433_2402_1_307 I A C ℓ)) (@AddCommGroupWithOne.toAddGroupWithOne.{0} (ZMod (ec23433_2402_1_307 I A C ℓ)) (@NonAssocRing.toAddCommGroupWithOne.{0} (ZMod (ec23433_2402_1_307 I A C ℓ)) (ec23433_2402_1_608 I A C ℓ)))) (ec23433_2402_1_1188 I A ec_h0 ec_h2 C n r u h ℓ hp)) (@Int.cast.{0} (ZMod (ec23433_2402_1_307 I A C ℓ)) (@AddGroupWithOne.toIntCast.{0} (ZMod (ec23433_2402_1_307 I A C ℓ)) (@AddCommGroupWithOne.toAddGroupWithOne.{0} (ZMod (ec23433_2402_1_307 I A C ℓ)) (@NonAssocRing.toAddCommGroupWithOne.{0} (ZMod (ec23433_2402_1_307 I A C ℓ)) (ec23433_2402_1_608 I A C ℓ)))) n_1)) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ) ↦ @Int.cast_mul.{0} (ZMod (ec23433_2402_1_307 I A C ℓ)) (ec23433_2402_1_608 I A C ℓ) (ec23433_2402_1_1188 I A ec_h0 ec_h2 C n r u h ℓ hp)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1197 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ), (∀ (i : I), OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (@Nat.cast.{0} Real Real.instNatCast (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.m I A C)) (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (ec23433_2402_1_192 r ℓ)) (ec23433_2402_1_1182 I A ec_h0 ec_h2 C n r u h ℓ hp i)) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (@Nat.cast.{0} Real Real.instNatCast (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.m I A C)) (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (ec23433_2402_1_192 r ℓ)) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.z I A C (ec23433_2402_1_1182 I A ec_h0 ec_h2 C n r u h ℓ hp)) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.short_z (ec23433_2402_1_192 r ℓ) n I ec_h0 A ec_h2 C (ec23433_2402_1_654 I A ec_h0 ec_h2 C n r h ℓ hp) (ec23433_2402_1_1182 I A ec_h0 ec_h2 C n r u h ℓ hp)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1198 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ), (∀ (i : I), OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (@Nat.cast.{0} Real Real.instNatCast (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.m I A C)) (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (ec23433_2402_1_192 r ℓ)) (ec23433_2402_1_1182 I A ec_h0 ec_h2 C n r u h ℓ hp i)) → ∀ (a : A) (i : I), OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (@Nat.cast.{0} Real Real.instNatCast (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.m I A C)) (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (ec23433_2402_1_192 r ℓ)) (@DFunLike.coe.{1, 1, 1} (@RingHom.{0, 0} (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) Int (@AddMonoidAlgebra.nonAssocSemiring.{0, 0} Int (@Finsupp.{0, 0} I Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} Int Int.instCommSemiring) (@Finsupp.instAddZeroClass.{0, 0} I Nat (@AddMonoid.toAddZeroClass.{0} Nat Nat.instAddMonoid))) (@Semiring.toNonAssocSemiring.{0} Int (@CommSemiring.toSemiring.{0} Int Int.instCommSemiring))) (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) (fun (x : @MvPolynomial.{0, 0} I Int Int.instCommSemiring) ↦ Int) (@RingHom.instFunLike.{0, 0} (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) Int (@AddMonoidAlgebra.nonAssocSemiring.{0, 0} Int (@Finsupp.{0, 0} I Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} Int Int.instCommSemiring) (@Finsupp.instAddZeroClass.{0, 0} I Nat (@AddMonoid.toAddZeroClass.{0} Nat Nat.instAddMonoid))) (@Semiring.toNonAssocSemiring.{0} Int (@CommSemiring.toSemiring.{0} Int Int.instCommSemiring))) (@MvPolynomial.eval.{0, 0} Int I Int.instCommSemiring (ec23433_2402_1_1182 I A ec_h0 ec_h2 C n r u h ℓ hp)) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.N I A C a i)) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.short_num (ec23433_2402_1_192 r ℓ) n I ec_h0 A ec_h2 C (ec23433_2402_1_654 I A ec_h0 ec_h2 C n r h ℓ hp) (ec23433_2402_1_1182 I A ec_h0 ec_h2 C n r u h ℓ hp)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1200 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ) {b : ZMod (ec23433_2402_1_307 I A C ℓ)}, @Eq.{1} (ZMod (ec23433_2402_1_307 I A C ℓ)) (ec23433_2402_1_1199 I A ec_h0 ec_h2 C n r u h ℓ hp) b → @Eq.{1} (ZMod (ec23433_2402_1_307 I A C ℓ)) b (ec23433_2402_1_1199 I A ec_h0 ec_h2 C n r u h ℓ hp) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ) ↦ @Eq.symm.{1} (ZMod (ec23433_2402_1_307 I A C ℓ)) (ec23433_2402_1_1199 I A ec_h0 ec_h2 C n r u h ℓ hp)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1201 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ) {a₂ : ZMod (ec23433_2402_1_307 I A C ℓ)} (f : ZMod (ec23433_2402_1_307 I A C ℓ) → Prop), @Eq.{1} (ZMod (ec23433_2402_1_307 I A C ℓ)) (ec23433_2402_1_1199 I A ec_h0 ec_h2 C n r u h ℓ hp) a₂ → @Eq.{1} Prop (f (ec23433_2402_1_1199 I A ec_h0 ec_h2 C n r u h ℓ hp)) (f a₂) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ) ↦ @ec23433_2402_1_337 I A C ℓ (ec23433_2402_1_1199 I A ec_h0 ec_h2 C n r u h ℓ hp)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1203 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ) {a₂ : ZMod (ec23433_2402_1_307 I A C ℓ)} (f : ZMod (ec23433_2402_1_307 I A C ℓ) → ZMod (ec23433_2402_1_307 I A C ℓ) → ZMod (ec23433_2402_1_307 I A C ℓ)), @Eq.{1} (ZMod (ec23433_2402_1_307 I A C ℓ)) (ec23433_2402_1_1202 I A ec_h0 ec_h2 C n r u h ℓ hp) a₂ → @Eq.{1} (ZMod (ec23433_2402_1_307 I A C ℓ) → ZMod (ec23433_2402_1_307 I A C ℓ)) (f (ec23433_2402_1_1202 I A ec_h0 ec_h2 C n r u h ℓ hp)) (f a₂) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ) ↦ @ec23433_2402_1_329 I A C ℓ (ZMod (ec23433_2402_1_307 I A C ℓ) → ZMod (ec23433_2402_1_307 I A C ℓ)) (ec23433_2402_1_1202 I A ec_h0 ec_h2 C n r u h ℓ hp)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1204 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ) {β : Prop}, @Eq.{1} Prop (@IsUnit.{0} (ZMod (ec23433_2402_1_307 I A C ℓ)) (ec23433_2402_1_659 I A C ℓ) (ec23433_2402_1_1199 I A ec_h0 ec_h2 C n r u h ℓ hp)) β → β → @IsUnit.{0} (ZMod (ec23433_2402_1_307 I A C ℓ)) (ec23433_2402_1_659 I A C ℓ) (ec23433_2402_1_1199 I A ec_h0 ec_h2 C n r u h ℓ hp) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ) ↦ @Eq.mpr.{0} (@IsUnit.{0} (ZMod (ec23433_2402_1_307 I A C ℓ)) (ec23433_2402_1_659 I A C ℓ) (ec23433_2402_1_1199 I A ec_h0 ec_h2 C n r u h ℓ hp))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1205 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ), @Eq.{1} (ZMod (ec23433_2402_1_307 I A C ℓ)) (ec23433_2402_1_1199 I A ec_h0 ec_h2 C n r u h ℓ hp) (ec23433_2402_1_692 I A C u ℓ) → @Eq.{1} (ZMod (ec23433_2402_1_307 I A C ℓ)) (ec23433_2402_1_692 I A C u ℓ) (ec23433_2402_1_1199 I A ec_h0 ec_h2 C n r u h ℓ hp) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ) ↦ @ec23433_2402_1_1200 I A ec_h0 ec_h2 C n r u h ℓ hp (ec23433_2402_1_692 I A C u ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1206 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ) {c : ZMod (ec23433_2402_1_307 I A C ℓ)}, @Eq.{1} (ZMod (ec23433_2402_1_307 I A C ℓ)) (ec23433_2402_1_692 I A C u ℓ) (ec23433_2402_1_1199 I A ec_h0 ec_h2 C n r u h ℓ hp) → @Eq.{1} (ZMod (ec23433_2402_1_307 I A C ℓ)) (ec23433_2402_1_1199 I A ec_h0 ec_h2 C n r u h ℓ hp) c → @Eq.{1} (ZMod (ec23433_2402_1_307 I A C ℓ)) (ec23433_2402_1_692 I A C u ℓ) c :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ) ↦ @ec23433_2402_1_311 I A C ℓ (ec23433_2402_1_692 I A C u ℓ) (ec23433_2402_1_1199 I A ec_h0 ec_h2 C n r u h ℓ hp)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1207 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ) (f : ZMod (ec23433_2402_1_307 I A C ℓ) → Prop), @Eq.{1} (ZMod (ec23433_2402_1_307 I A C ℓ)) (ec23433_2402_1_1199 I A ec_h0 ec_h2 C n r u h ℓ hp) (ec23433_2402_1_692 I A C u ℓ) → @Eq.{1} Prop (f (ec23433_2402_1_1199 I A ec_h0 ec_h2 C n r u h ℓ hp)) (f (ec23433_2402_1_692 I A C u ℓ)) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ) ↦ @ec23433_2402_1_1201 I A ec_h0 ec_h2 C n r u h ℓ hp (ec23433_2402_1_692 I A C u ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1208 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ) {β : Prop}, @Eq.{1} Prop (@Eq.{1} (ZMod (ec23433_2402_1_307 I A C ℓ)) (ec23433_2402_1_1199 I A ec_h0 ec_h2 C n r u h ℓ hp) (ec23433_2402_1_749 I A C ℓ)) β → β → @Eq.{1} (ZMod (ec23433_2402_1_307 I A C ℓ)) (ec23433_2402_1_1199 I A ec_h0 ec_h2 C n r u h ℓ hp) (ec23433_2402_1_749 I A C ℓ) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ) ↦ @Eq.mpr.{0} (@Eq.{1} (ZMod (ec23433_2402_1_307 I A C ℓ)) (ec23433_2402_1_1199 I A ec_h0 ec_h2 C n r u h ℓ hp) (ec23433_2402_1_749 I A C ℓ))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1209 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ) (f : ZMod (ec23433_2402_1_307 I A C ℓ) → ZMod (ec23433_2402_1_307 I A C ℓ) → ZMod (ec23433_2402_1_307 I A C ℓ)), @Eq.{1} (ZMod (ec23433_2402_1_307 I A C ℓ)) (ec23433_2402_1_1202 I A ec_h0 ec_h2 C n r u h ℓ hp) (ec23433_2402_1_692 I A C u ℓ) → @Eq.{1} (ZMod (ec23433_2402_1_307 I A C ℓ) → ZMod (ec23433_2402_1_307 I A C ℓ)) (f (ec23433_2402_1_1202 I A ec_h0 ec_h2 C n r u h ℓ hp)) (f (ec23433_2402_1_692 I A C u ℓ)) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ) ↦ @ec23433_2402_1_1203 I A ec_h0 ec_h2 C n r u h ℓ hp (ec23433_2402_1_692 I A C u ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1210 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ), @Eq.{1} Int (ec23433_2402_1_1188 I A ec_h0 ec_h2 C n r u h ℓ hp) ec23433_2402_1_70 → @Eq.{1} Prop (@Eq.{1} (ZMod (ec23433_2402_1_307 I A C ℓ)) (ec23433_2402_1_681 I A C ℓ (ec23433_2402_1_1188 I A ec_h0 ec_h2 C n r u h ℓ hp)) (ec23433_2402_1_749 I A C ℓ)) (@Eq.{1} (ZMod (ec23433_2402_1_307 I A C ℓ)) (ec23433_2402_1_681 I A C ℓ ec23433_2402_1_70) (ec23433_2402_1_749 I A C ℓ)) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ) ↦ ec23433_2402_1_1191 I A ec_h0 ec_h2 C n r u h ℓ hp fun (_a : Int) ↦ @Eq.{1} (ZMod (ec23433_2402_1_307 I A C ℓ)) (ec23433_2402_1_681 I A C ℓ _a) (ec23433_2402_1_749 I A C ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1211 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ), @Eq.{1} (ZMod (ec23433_2402_1_307 I A C ℓ)) (ec23433_2402_1_1199 I A ec_h0 ec_h2 C n r u h ℓ hp) (ec23433_2402_1_692 I A C u ℓ) → @Eq.{1} Prop (@IsUnit.{0} (ZMod (ec23433_2402_1_307 I A C ℓ)) (ec23433_2402_1_659 I A C ℓ) (ec23433_2402_1_1199 I A ec_h0 ec_h2 C n r u h ℓ hp)) (@IsUnit.{0} (ZMod (ec23433_2402_1_307 I A C ℓ)) (ec23433_2402_1_659 I A C ℓ) (ec23433_2402_1_692 I A C u ℓ)) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ) ↦ ec23433_2402_1_1207 I A ec_h0 ec_h2 C n r u h ℓ hp fun (_a : ZMod (ec23433_2402_1_307 I A C ℓ)) ↦ @IsUnit.{0} (ZMod (ec23433_2402_1_307 I A C ℓ)) (ec23433_2402_1_659 I A C ℓ) _a

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1213 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ) {f₂ : ZMod (ec23433_2402_1_307 I A C ℓ) → ZMod (ec23433_2402_1_307 I A C ℓ)} {a₁ a₂ : ZMod (ec23433_2402_1_307 I A C ℓ)}, @Eq.{1} (ZMod (ec23433_2402_1_307 I A C ℓ) → ZMod (ec23433_2402_1_307 I A C ℓ)) (ec23433_2402_1_1212 I A ec_h0 ec_h2 C n r u h ℓ hp) f₂ → @Eq.{1} (ZMod (ec23433_2402_1_307 I A C ℓ)) a₁ a₂ → @Eq.{1} (ZMod (ec23433_2402_1_307 I A C ℓ)) (ec23433_2402_1_1212 I A ec_h0 ec_h2 C n r u h ℓ hp a₁) (f₂ a₂) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ) ↦ @congr.{1, 1} (ZMod (ec23433_2402_1_307 I A C ℓ)) (ZMod (ec23433_2402_1_307 I A C ℓ)) (ec23433_2402_1_1212 I A ec_h0 ec_h2 C n r u h ℓ hp)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1214 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ), @Eq.{1} Prop (@IsUnit.{0} (ZMod (ec23433_2402_1_307 I A C ℓ)) (ec23433_2402_1_659 I A C ℓ) (ec23433_2402_1_1199 I A ec_h0 ec_h2 C n r u h ℓ hp)) (@IsUnit.{0} (ZMod (ec23433_2402_1_307 I A C ℓ)) (ec23433_2402_1_659 I A C ℓ) (ec23433_2402_1_692 I A C u ℓ)) → @IsUnit.{0} (ZMod (ec23433_2402_1_307 I A C ℓ)) (ec23433_2402_1_659 I A C ℓ) (ec23433_2402_1_692 I A C u ℓ) → @IsUnit.{0} (ZMod (ec23433_2402_1_307 I A C ℓ)) (ec23433_2402_1_659 I A C ℓ) (ec23433_2402_1_1199 I A ec_h0 ec_h2 C n r u h ℓ hp) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ) ↦ @ec23433_2402_1_1204 I A ec_h0 ec_h2 C n r u h ℓ hp (@IsUnit.{0} (ZMod (ec23433_2402_1_307 I A C ℓ)) (ec23433_2402_1_659 I A C ℓ) (ec23433_2402_1_692 I A C u ℓ))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1215 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ), @Eq.{1} (ZMod (ec23433_2402_1_307 I A C ℓ)) (ec23433_2402_1_692 I A C u ℓ) (ec23433_2402_1_1199 I A ec_h0 ec_h2 C n r u h ℓ hp) → @Eq.{1} (ZMod (ec23433_2402_1_307 I A C ℓ)) (ec23433_2402_1_1199 I A ec_h0 ec_h2 C n r u h ℓ hp) (ec23433_2402_1_749 I A C ℓ) → @Eq.{1} (ZMod (ec23433_2402_1_307 I A C ℓ)) (ec23433_2402_1_692 I A C u ℓ) (ec23433_2402_1_749 I A C ℓ) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ) ↦ @ec23433_2402_1_1206 I A ec_h0 ec_h2 C n r u h ℓ hp (ec23433_2402_1_749 I A C ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1216 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ), @Eq.{1} Prop (@IsUnit.{0} (ZMod (ec23433_2402_1_307 I A C ℓ)) (ec23433_2402_1_659 I A C ℓ) (ec23433_2402_1_1199 I A ec_h0 ec_h2 C n r u h ℓ hp)) (@IsUnit.{0} (ZMod (ec23433_2402_1_307 I A C ℓ)) (ec23433_2402_1_659 I A C ℓ) (ec23433_2402_1_692 I A C u ℓ)) → @Eq.{1} Prop (@IsUnit.{0} (ZMod (ec23433_2402_1_307 I A C ℓ)) (ec23433_2402_1_659 I A C ℓ) (ec23433_2402_1_1199 I A ec_h0 ec_h2 C n r u h ℓ hp)) (@IsUnit.{0} (ZMod (ec23433_2402_1_307 I A C ℓ)) (ec23433_2402_1_659 I A C ℓ) (ec23433_2402_1_692 I A C u ℓ)) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ) ↦ @id.{0} (@Eq.{1} Prop (@IsUnit.{0} (ZMod (ec23433_2402_1_307 I A C ℓ)) (ec23433_2402_1_659 I A C ℓ) (ec23433_2402_1_1199 I A ec_h0 ec_h2 C n r u h ℓ hp)) (@IsUnit.{0} (ZMod (ec23433_2402_1_307 I A C ℓ)) (ec23433_2402_1_659 I A C ℓ) (ec23433_2402_1_692 I A C u ℓ)))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1217 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ), @Eq.{1} (ZMod (ec23433_2402_1_307 I A C ℓ)) (ec23433_2402_1_1202 I A ec_h0 ec_h2 C n r u h ℓ hp) (ec23433_2402_1_692 I A C u ℓ) → @Eq.{1} (ZMod (ec23433_2402_1_307 I A C ℓ) → ZMod (ec23433_2402_1_307 I A C ℓ)) (ec23433_2402_1_758 I A C ℓ (ec23433_2402_1_1202 I A ec_h0 ec_h2 C n r u h ℓ hp)) (ec23433_2402_1_758 I A C ℓ (ec23433_2402_1_692 I A C u ℓ)) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ) ↦ ec23433_2402_1_1209 I A ec_h0 ec_h2 C n r u h ℓ hp (ec23433_2402_1_758 I A C ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1218 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ), @Eq.{1} Prop (@Eq.{1} (ZMod (ec23433_2402_1_307 I A C ℓ)) (ec23433_2402_1_1199 I A ec_h0 ec_h2 C n r u h ℓ hp) (ec23433_2402_1_749 I A C ℓ)) (@Eq.{1} (ZMod (ec23433_2402_1_307 I A C ℓ)) (ec23433_2402_1_688 I A C ℓ) (ec23433_2402_1_749 I A C ℓ)) → @Eq.{1} (ZMod (ec23433_2402_1_307 I A C ℓ)) (ec23433_2402_1_688 I A C ℓ) (ec23433_2402_1_749 I A C ℓ) → @Eq.{1} (ZMod (ec23433_2402_1_307 I A C ℓ)) (ec23433_2402_1_1199 I A ec_h0 ec_h2 C n r u h ℓ hp) (ec23433_2402_1_749 I A C ℓ) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ) ↦ @ec23433_2402_1_1208 I A ec_h0 ec_h2 C n r u h ℓ hp (@Eq.{1} (ZMod (ec23433_2402_1_307 I A C ℓ)) (ec23433_2402_1_688 I A C ℓ) (ec23433_2402_1_749 I A C ℓ))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1219 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ), @Eq.{1} Prop (@Eq.{1} (ZMod (ec23433_2402_1_307 I A C ℓ)) (ec23433_2402_1_1199 I A ec_h0 ec_h2 C n r u h ℓ hp) (ec23433_2402_1_749 I A C ℓ)) (@Eq.{1} (ZMod (ec23433_2402_1_307 I A C ℓ)) (ec23433_2402_1_688 I A C ℓ) (ec23433_2402_1_749 I A C ℓ)) → @Eq.{1} Prop (@Eq.{1} (ZMod (ec23433_2402_1_307 I A C ℓ)) (ec23433_2402_1_1199 I A ec_h0 ec_h2 C n r u h ℓ hp) (ec23433_2402_1_749 I A C ℓ)) (@Eq.{1} (ZMod (ec23433_2402_1_307 I A C ℓ)) (ec23433_2402_1_688 I A C ℓ) (ec23433_2402_1_749 I A C ℓ)) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ) ↦ @id.{0} (@Eq.{1} Prop (@Eq.{1} (ZMod (ec23433_2402_1_307 I A C ℓ)) (ec23433_2402_1_1199 I A ec_h0 ec_h2 C n r u h ℓ hp) (ec23433_2402_1_749 I A C ℓ)) (@Eq.{1} (ZMod (ec23433_2402_1_307 I A C ℓ)) (ec23433_2402_1_688 I A C ℓ) (ec23433_2402_1_749 I A C ℓ)))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1220 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ) {a₁ a₂ : ZMod (ec23433_2402_1_307 I A C ℓ)}, @Eq.{1} (ZMod (ec23433_2402_1_307 I A C ℓ) → ZMod (ec23433_2402_1_307 I A C ℓ)) (ec23433_2402_1_1212 I A ec_h0 ec_h2 C n r u h ℓ hp) (ec23433_2402_1_839 I A C u ℓ) → @Eq.{1} (ZMod (ec23433_2402_1_307 I A C ℓ)) a₁ a₂ → @Eq.{1} (ZMod (ec23433_2402_1_307 I A C ℓ)) (ec23433_2402_1_1212 I A ec_h0 ec_h2 C n r u h ℓ hp a₁) (ec23433_2402_1_839 I A C u ℓ a₂) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ) ↦ @ec23433_2402_1_1213 I A ec_h0 ec_h2 C n r u h ℓ hp (ec23433_2402_1_839 I A C u ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1230 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ) (i : I), OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (ec23433_2402_1_440 I A C r ℓ) (ec23433_2402_1_1229 I A ec_h0 ec_h2 C n r u h ℓ hp i) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ) (i : I) ↦ @And.right (@Eq.{1} (ZMod (ec23433_2402_1_307 I A C ℓ)) (ec23433_2402_1_1228 I A C ℓ (ec23433_2402_1_1229 I A ec_h0 ec_h2 C n r u h ℓ hp i)) (ec23433_2402_1_1228 I A C ℓ (ec23433_2402_1_52 I A u i))) (OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (ec23433_2402_1_440 I A C r ℓ) (ec23433_2402_1_1229 I A ec_h0 ec_h2 C n r u h ℓ hp i)) (ec23433_2402_1_1179 I A ec_h0 ec_h2 C n r u h ℓ hp i)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1233 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ) (a : A), @Eq.{1} (ZMod (ec23433_2402_1_307 I A C ℓ)) (ec23433_2402_1_1231 I A C ℓ (ec23433_2402_1_1232 I A ec_h0 ec_h2 C n r u h ℓ hp a)) (ec23433_2402_1_1231 I A C ℓ (ec23433_2402_1_53 I A u a)) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ) (a : A) ↦ @And.left (@Eq.{1} (ZMod (ec23433_2402_1_307 I A C ℓ)) (ec23433_2402_1_1231 I A C ℓ (ec23433_2402_1_1232 I A ec_h0 ec_h2 C n r u h ℓ hp a)) (ec23433_2402_1_1231 I A C ℓ (ec23433_2402_1_53 I A u a))) (OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (ec23433_2402_1_440 I A C r ℓ) (ec23433_2402_1_1232 I A ec_h0 ec_h2 C n r u h ℓ hp a)) (ec23433_2402_1_1176 I A ec_h0 ec_h2 C n r u h ℓ hp a)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1236 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ) (i : I), @Eq.{1} (ZMod (ec23433_2402_1_307 I A C ℓ)) (ec23433_2402_1_1234 I A C ℓ (ec23433_2402_1_1235 I A ec_h0 ec_h2 C n r u h ℓ hp i)) (ec23433_2402_1_1234 I A C ℓ (ec23433_2402_1_52 I A u i)) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ) (i : I) ↦ @And.left (@Eq.{1} (ZMod (ec23433_2402_1_307 I A C ℓ)) (ec23433_2402_1_1234 I A C ℓ (ec23433_2402_1_1235 I A ec_h0 ec_h2 C n r u h ℓ hp i)) (ec23433_2402_1_1234 I A C ℓ (ec23433_2402_1_52 I A u i))) (OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (ec23433_2402_1_440 I A C r ℓ) (ec23433_2402_1_1235 I A ec_h0 ec_h2 C n r u h ℓ hp i)) (ec23433_2402_1_1179 I A ec_h0 ec_h2 C n r u h ℓ hp i)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1237 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ) (p : @MvPolynomial.{0, 0} I Int Int.instCommSemiring), @Eq.{1} (ZMod (ec23433_2402_1_307 I A C ℓ)) (@Int.cast.{0} (ZMod (ec23433_2402_1_307 I A C ℓ)) (@AddGroupWithOne.toIntCast.{0} (ZMod (ec23433_2402_1_307 I A C ℓ)) (@Ring.toAddGroupWithOne.{0} (ZMod (ec23433_2402_1_307 I A C ℓ)) (@CommRing.toRing.{0} (ZMod (ec23433_2402_1_307 I A C ℓ)) (ec23433_2402_1_309 I A C ℓ)))) (@DFunLike.coe.{1, 1, 1} (@RingHom.{0, 0} (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) Int (@AddMonoidAlgebra.nonAssocSemiring.{0, 0} Int (@Finsupp.{0, 0} I Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} Int Int.instCommSemiring) (@Finsupp.instAddZeroClass.{0, 0} I Nat (@AddMonoid.toAddZeroClass.{0} Nat Nat.instAddMonoid))) (@Semiring.toNonAssocSemiring.{0} Int (@CommSemiring.toSemiring.{0} Int Int.instCommSemiring))) (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) (fun (x : @MvPolynomial.{0, 0} I Int Int.instCommSemiring) ↦ Int) (@RingHom.instFunLike.{0, 0} (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) Int (@AddMonoidAlgebra.nonAssocSemiring.{0, 0} Int (@Finsupp.{0, 0} I Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} Int Int.instCommSemiring) (@Finsupp.instAddZeroClass.{0, 0} I Nat (@AddMonoid.toAddZeroClass.{0} Nat Nat.instAddMonoid))) (@Semiring.toNonAssocSemiring.{0} Int (@CommSemiring.toSemiring.{0} Int Int.instCommSemiring))) (@MvPolynomial.eval.{0, 0} Int I Int.instCommSemiring (ec23433_2402_1_1182 I A ec_h0 ec_h2 C n r u h ℓ hp)) p)) (@Int.cast.{0} (ZMod (ec23433_2402_1_307 I A C ℓ)) (@AddGroupWithOne.toIntCast.{0} (ZMod (ec23433_2402_1_307 I A C ℓ)) (@Ring.toAddGroupWithOne.{0} (ZMod (ec23433_2402_1_307 I A C ℓ)) (@CommRing.toRing.{0} (ZMod (ec23433_2402_1_307 I A C ℓ)) (ec23433_2402_1_309 I A C ℓ)))) (@DFunLike.coe.{1, 1, 1} (@RingHom.{0, 0} (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) Int (@AddMonoidAlgebra.nonAssocSemiring.{0, 0} Int (@Finsupp.{0, 0} I Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} Int Int.instCommSemiring) (@Finsupp.instAddZeroClass.{0, 0} I Nat (@AddMonoid.toAddZeroClass.{0} Nat Nat.instAddMonoid))) (@Semiring.toNonAssocSemiring.{0} Int (@CommSemiring.toSemiring.{0} Int Int.instCommSemiring))) (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) (fun (x : @MvPolynomial.{0, 0} I Int Int.instCommSemiring) ↦ Int) (@RingHom.instFunLike.{0, 0} (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) Int (@AddMonoidAlgebra.nonAssocSemiring.{0, 0} Int (@Finsupp.{0, 0} I Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} Int Int.instCommSemiring) (@Finsupp.instAddZeroClass.{0, 0} I Nat (@AddMonoid.toAddZeroClass.{0} Nat Nat.instAddMonoid))) (@Semiring.toNonAssocSemiring.{0} Int (@CommSemiring.toSemiring.{0} Int Int.instCommSemiring))) (@MvPolynomial.eval.{0, 0} Int I Int.instCommSemiring (ec23433_2402_1_52 I A u)) p)) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ) ↦ ec23433_2402_1_1193 I A ec_h0 ec_h2 C n r u h ℓ hp (ec23433_2402_1_1236 I A ec_h0 ec_h2 C n r u h ℓ hp)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1238 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ), @Eq.{1} (ZMod (ec23433_2402_1_307 I A C ℓ)) (@Int.cast.{0} (ZMod (ec23433_2402_1_307 I A C ℓ)) (@AddGroupWithOne.toIntCast.{0} (ZMod (ec23433_2402_1_307 I A C ℓ)) (@Ring.toAddGroupWithOne.{0} (ZMod (ec23433_2402_1_307 I A C ℓ)) (@CommRing.toRing.{0} (ZMod (ec23433_2402_1_307 I A C ℓ)) (ec23433_2402_1_309 I A C ℓ)))) (@DFunLike.coe.{1, 1, 1} (@RingHom.{0, 0} (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) Int (@AddMonoidAlgebra.nonAssocSemiring.{0, 0} Int (@Finsupp.{0, 0} I Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} Int Int.instCommSemiring) (@Finsupp.instAddZeroClass.{0, 0} I Nat (@AddMonoid.toAddZeroClass.{0} Nat Nat.instAddMonoid))) (@Semiring.toNonAssocSemiring.{0} Int (@CommSemiring.toSemiring.{0} Int Int.instCommSemiring))) (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) (fun (x : @MvPolynomial.{0, 0} I Int Int.instCommSemiring) ↦ Int) (@RingHom.instFunLike.{0, 0} (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) Int (@AddMonoidAlgebra.nonAssocSemiring.{0, 0} Int (@Finsupp.{0, 0} I Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} Int Int.instCommSemiring) (@Finsupp.instAddZeroClass.{0, 0} I Nat (@AddMonoid.toAddZeroClass.{0} Nat Nat.instAddMonoid))) (@Semiring.toNonAssocSemiring.{0} Int (@CommSemiring.toSemiring.{0} Int Int.instCommSemiring))) (@MvPolynomial.eval.{0, 0} Int I Int.instCommSemiring (ec23433_2402_1_1182 I A ec_h0 ec_h2 C n r u h ℓ hp)) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Z I A C))) (@Int.cast.{0} (ZMod (ec23433_2402_1_307 I A C ℓ)) (@AddGroupWithOne.toIntCast.{0} (ZMod (ec23433_2402_1_307 I A C ℓ)) (@Ring.toAddGroupWithOne.{0} (ZMod (ec23433_2402_1_307 I A C ℓ)) (@CommRing.toRing.{0} (ZMod (ec23433_2402_1_307 I A C ℓ)) (ec23433_2402_1_309 I A C ℓ)))) (@DFunLike.coe.{1, 1, 1} (@RingHom.{0, 0} (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) Int (@AddMonoidAlgebra.nonAssocSemiring.{0, 0} Int (@Finsupp.{0, 0} I Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} Int Int.instCommSemiring) (@Finsupp.instAddZeroClass.{0, 0} I Nat (@AddMonoid.toAddZeroClass.{0} Nat Nat.instAddMonoid))) (@Semiring.toNonAssocSemiring.{0} Int (@CommSemiring.toSemiring.{0} Int Int.instCommSemiring))) (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) (fun (x : @MvPolynomial.{0, 0} I Int Int.instCommSemiring) ↦ Int) (@RingHom.instFunLike.{0, 0} (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) Int (@AddMonoidAlgebra.nonAssocSemiring.{0, 0} Int (@Finsupp.{0, 0} I Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} Int Int.instCommSemiring) (@Finsupp.instAddZeroClass.{0, 0} I Nat (@AddMonoid.toAddZeroClass.{0} Nat Nat.instAddMonoid))) (@Semiring.toNonAssocSemiring.{0} Int (@CommSemiring.toSemiring.{0} Int Int.instCommSemiring))) (@MvPolynomial.eval.{0, 0} Int I Int.instCommSemiring (ec23433_2402_1_52 I A u)) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Z I A C))) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ) ↦ ec23433_2402_1_1237 I A ec_h0 ec_h2 C n r u h ℓ hp (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Z I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1239 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ), OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (@Nat.cast.{0} Real Real.instNatCast (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.m I A C)) (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (ec23433_2402_1_192 r ℓ)) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.z I A C (ec23433_2402_1_1182 I A ec_h0 ec_h2 C n r u h ℓ hp)) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ) ↦ ec23433_2402_1_1197 I A ec_h0 ec_h2 C n r u h ℓ hp (ec23433_2402_1_1230 I A ec_h0 ec_h2 C n r u h ℓ hp)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1240 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ) (a : A) (i : I), OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (@Nat.cast.{0} Real Real.instNatCast (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.m I A C)) (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (ec23433_2402_1_192 r ℓ)) (@DFunLike.coe.{1, 1, 1} (@RingHom.{0, 0} (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) Int (@AddMonoidAlgebra.nonAssocSemiring.{0, 0} Int (@Finsupp.{0, 0} I Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} Int Int.instCommSemiring) (@Finsupp.instAddZeroClass.{0, 0} I Nat (@AddMonoid.toAddZeroClass.{0} Nat Nat.instAddMonoid))) (@Semiring.toNonAssocSemiring.{0} Int (@CommSemiring.toSemiring.{0} Int Int.instCommSemiring))) (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) (fun (x : @MvPolynomial.{0, 0} I Int Int.instCommSemiring) ↦ Int) (@RingHom.instFunLike.{0, 0} (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) Int (@AddMonoidAlgebra.nonAssocSemiring.{0, 0} Int (@Finsupp.{0, 0} I Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} Int Int.instCommSemiring) (@Finsupp.instAddZeroClass.{0, 0} I Nat (@AddMonoid.toAddZeroClass.{0} Nat Nat.instAddMonoid))) (@Semiring.toNonAssocSemiring.{0} Int (@CommSemiring.toSemiring.{0} Int Int.instCommSemiring))) (@MvPolynomial.eval.{0, 0} Int I Int.instCommSemiring (ec23433_2402_1_1182 I A ec_h0 ec_h2 C n r u h ℓ hp)) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.N I A C a i)) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ) ↦ ec23433_2402_1_1198 I A ec_h0 ec_h2 C n r u h ℓ hp (ec23433_2402_1_1230 I A ec_h0 ec_h2 C n r u h ℓ hp)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1244 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ) (a : A), OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (ec23433_2402_1_439 I A C r ℓ) (ec23433_2402_1_1243 I A ec_h0 ec_h2 C n r u h ℓ hp a) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ) (a : A) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short.mono (ec23433_2402_1_1242 I A C r ℓ) (ec23433_2402_1_439 I A C r ℓ) (ec23433_2402_1_1243 I A ec_h0 ec_h2 C n r u h ℓ hp a) (@And.right (@Eq.{1} (ZMod (ec23433_2402_1_307 I A C ℓ)) (ec23433_2402_1_1241 I A C ℓ (ec23433_2402_1_1243 I A ec_h0 ec_h2 C n r u h ℓ hp a)) (ec23433_2402_1_1241 I A C ℓ (ec23433_2402_1_53 I A u a))) (OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (ec23433_2402_1_1242 I A C r ℓ) (ec23433_2402_1_1243 I A ec_h0 ec_h2 C n r u h ℓ hp a)) (ec23433_2402_1_1176 I A ec_h0 ec_h2 C n r u h ℓ hp a)) (ec23433_2402_1_1135 I A ec_h0 ec_h2 C n r h ℓ hp)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1245 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ), @Eq.{1} (ZMod (ec23433_2402_1_307 I A C ℓ)) (ec23433_2402_1_692 I A C u ℓ) (ec23433_2402_1_1199 I A ec_h0 ec_h2 C n r u h ℓ hp) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ) ↦ ec23433_2402_1_1205 I A ec_h0 ec_h2 C n r u h ℓ hp (ec23433_2402_1_1238 I A ec_h0 ec_h2 C n r u h ℓ hp)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1246 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ), @Eq.{1} Prop (@IsUnit.{0} (ZMod (ec23433_2402_1_307 I A C ℓ)) (ec23433_2402_1_659 I A C ℓ) (ec23433_2402_1_1199 I A ec_h0 ec_h2 C n r u h ℓ hp)) (@IsUnit.{0} (ZMod (ec23433_2402_1_307 I A C ℓ)) (ec23433_2402_1_659 I A C ℓ) (ec23433_2402_1_692 I A C u ℓ)) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ) ↦ ec23433_2402_1_1211 I A ec_h0 ec_h2 C n r u h ℓ hp (ec23433_2402_1_1238 I A ec_h0 ec_h2 C n r u h ℓ hp)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1247 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ), @Eq.{1} (ZMod (ec23433_2402_1_307 I A C ℓ) → ZMod (ec23433_2402_1_307 I A C ℓ)) (ec23433_2402_1_758 I A C ℓ (ec23433_2402_1_1202 I A ec_h0 ec_h2 C n r u h ℓ hp)) (ec23433_2402_1_758 I A C ℓ (ec23433_2402_1_692 I A C u ℓ)) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ) ↦ ec23433_2402_1_1217 I A ec_h0 ec_h2 C n r u h ℓ hp (ec23433_2402_1_1238 I A ec_h0 ec_h2 C n r u h ℓ hp)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1248 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ), @Eq.{1} (ZMod (ec23433_2402_1_307 I A C ℓ)) (ec23433_2402_1_1199 I A ec_h0 ec_h2 C n r u h ℓ hp) (ec23433_2402_1_749 I A C ℓ) → @Eq.{1} (ZMod (ec23433_2402_1_307 I A C ℓ)) (ec23433_2402_1_692 I A C u ℓ) (ec23433_2402_1_749 I A C ℓ) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ) ↦ ec23433_2402_1_1215 I A ec_h0 ec_h2 C n r u h ℓ hp (ec23433_2402_1_1245 I A ec_h0 ec_h2 C n r u h ℓ hp)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1249 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ), @Eq.{1} Prop (@IsUnit.{0} (ZMod (ec23433_2402_1_307 I A C ℓ)) (ec23433_2402_1_659 I A C ℓ) (ec23433_2402_1_1199 I A ec_h0 ec_h2 C n r u h ℓ hp)) (@IsUnit.{0} (ZMod (ec23433_2402_1_307 I A C ℓ)) (ec23433_2402_1_659 I A C ℓ) (ec23433_2402_1_692 I A C u ℓ)) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ) ↦ ec23433_2402_1_1216 I A ec_h0 ec_h2 C n r u h ℓ hp (ec23433_2402_1_1246 I A ec_h0 ec_h2 C n r u h ℓ hp)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1250 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ), @IsUnit.{0} (ZMod (ec23433_2402_1_307 I A C ℓ)) (ec23433_2402_1_659 I A C ℓ) (ec23433_2402_1_692 I A C u ℓ) → @IsUnit.{0} (ZMod (ec23433_2402_1_307 I A C ℓ)) (ec23433_2402_1_659 I A C ℓ) (ec23433_2402_1_1199 I A ec_h0 ec_h2 C n r u h ℓ hp) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ) ↦ ec23433_2402_1_1214 I A ec_h0 ec_h2 C n r u h ℓ hp (ec23433_2402_1_1249 I A ec_h0 ec_h2 C n r u h ℓ hp)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1251 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ), Not (@Dvd.dvd.{0} Int Int.instDvd (@Nat.cast.{0} Int instNatCastInt ℓ) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.z I A C (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData.x I A u))) → @IsUnit.{0} (ZMod (ec23433_2402_1_307 I A C ℓ)) (ec23433_2402_1_659 I A C ℓ) (ec23433_2402_1_1199 I A ec_h0 ec_h2 C n r u h ℓ hp) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ) (he : Not (@Dvd.dvd.{0} Int Int.instDvd (@Nat.cast.{0} Int instNatCastInt ℓ) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.z I A C (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData.x I A u)))) ↦ ec23433_2402_1_1250 I A ec_h0 ec_h2 C n r u h ℓ hp (ec23433_2402_1_865 I A C u ℓ hp he)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1256 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ), Not (@Dvd.dvd.{0} Int Int.instDvd (@Nat.cast.{0} Int instNatCastInt ℓ) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.z I A C (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData.x I A u))) → @Eq.{1} Int (ec23433_2402_1_1188 I A ec_h0 ec_h2 C n r u h ℓ hp) ec23433_2402_1_70 → False :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ) (he : Not (@Dvd.dvd.{0} Int Int.instDvd (@Nat.cast.{0} Int instNatCastInt ℓ) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.z I A C (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData.x I A u)))) (h0 : @Eq.{1} Int (ec23433_2402_1_1188 I A ec_h0 ec_h2 C n r u h ℓ hp) ec23433_2402_1_70) ↦ @IsUnit.ne_zero.{0} (ZMod (ec23433_2402_1_1255 I A C ℓ)) (ec23433_2402_1_660 I A C ℓ) (@ZMod.nontrivial (ec23433_2402_1_1255 I A C ℓ) (ec23433_2402_1_559 I A C ℓ hp)) (ec23433_2402_1_692 I A C u ℓ) (ec23433_2402_1_865 I A C u ℓ hp he) (ec23433_2402_1_1248 I A ec_h0 ec_h2 C n r u h ℓ hp (ec23433_2402_1_1218 I A ec_h0 ec_h2 C n r u h ℓ hp (ec23433_2402_1_1219 I A ec_h0 ec_h2 C n r u h ℓ hp (ec23433_2402_1_1210 I A ec_h0 ec_h2 C n r u h ℓ hp h0)) (@Eq.mpr.{0} (@Eq.{1} (ZMod (ec23433_2402_1_1255 I A C ℓ)) (ec23433_2402_1_1252 I A C ℓ) (ec23433_2402_1_1253 I A C ℓ)) (@Eq.{1} (ZMod (ec23433_2402_1_1255 I A C ℓ)) (ec23433_2402_1_1254 I A C ℓ) (ec23433_2402_1_1253 I A C ℓ)) (@id.{0} (@Eq.{1} Prop (@Eq.{1} (ZMod (ec23433_2402_1_1255 I A C ℓ)) (ec23433_2402_1_1252 I A C ℓ) (ec23433_2402_1_1253 I A C ℓ)) (@Eq.{1} (ZMod (ec23433_2402_1_1255 I A C ℓ)) (ec23433_2402_1_1254 I A C ℓ) (ec23433_2402_1_1253 I A C ℓ))) (@ec23433_2402_1_337 I A C ℓ (ec23433_2402_1_1252 I A C ℓ) (ec23433_2402_1_1254 I A C ℓ) (fun (_a : ZMod (ec23433_2402_1_1255 I A C ℓ)) ↦ @Eq.{1} (ZMod (ec23433_2402_1_1255 I A C ℓ)) _a (ec23433_2402_1_1253 I A C ℓ)) (@Int.cast_zero.{0} (ZMod (ec23433_2402_1_1255 I A C ℓ)) (ec23433_2402_1_609 I A C ℓ)))) (@Eq.refl.{1} (ZMod (ec23433_2402_1_1255 I A C ℓ)) (ec23433_2402_1_1254 I A C ℓ)))))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1262 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (ℓ : Nat) {a₁ a₂ : ZMod (ec23433_2402_1_307 I A C ℓ)} (f : ZMod (ec23433_2402_1_307 I A C ℓ) → Prop), @Eq.{1} (ZMod (ec23433_2402_1_307 I A C ℓ)) a₁ a₂ → @Eq.{1} Prop (f a₁) (f a₂) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (ℓ : Nat) ↦ @ec23433_2402_1_337 I A C ℓ

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1271 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (r : Real) (ℓ : Nat) {a : Int}, OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (ec23433_2402_1_622 I A C r ℓ) a → @LE.le.{0} Real Real.instLE (ec23433_2402_1_622 I A C r ℓ) (ec23433_2402_1_439 I A C r ℓ) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (ec23433_2402_1_439 I A C r ℓ) a :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (r : Real) (ℓ : Nat) ↦ @ec23433_2402_1_672 I A C r ℓ

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1282 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ), Not (@Dvd.dvd.{0} Int Int.instDvd (@Nat.cast.{0} Int instNatCastInt ℓ) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.z I A C (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData.x I A u))) → @Eq.{1} Int (ec23433_2402_1_1188 I A ec_h0 ec_h2 C n r u h ℓ hp) ec23433_2402_1_70 → False :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ) (he : Not (@Dvd.dvd.{0} Int Int.instDvd (@Nat.cast.{0} Int instNatCastInt ℓ) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.z I A C (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData.x I A u)))) ↦ ec23433_2402_1_1256 I A ec_h0 ec_h2 C n r u h ℓ hp he

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1287 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (ℓ : Nat) {a₁ a₂ : ZMod (ec23433_2402_1_307 I A C ℓ)} (f : ZMod (ec23433_2402_1_307 I A C ℓ) → Prop), @Eq.{1} (ZMod (ec23433_2402_1_307 I A C ℓ)) a₁ a₂ → @Eq.{1} Prop (f a₁) (f a₂) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (ℓ : Nat) ↦ @ec23433_2402_1_1262 I A C ℓ

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1293 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (r : Real) (ℓ : Nat) {a : Int}, OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (ec23433_2402_1_622 I A C r ℓ) a → @LE.le.{0} Real Real.instLE (ec23433_2402_1_622 I A C r ℓ) (ec23433_2402_1_439 I A C r ℓ) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (ec23433_2402_1_439 I A C r ℓ) a :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (r : Real) (ℓ : Nat) ↦ @ec23433_2402_1_1271 I A C r ℓ

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1308 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ), Not (@Dvd.dvd.{0} Int Int.instDvd (@Nat.cast.{0} Int instNatCastInt ℓ) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.z I A C (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData.x I A u))) → ∀ (c : Int), And (@Ne.{1} Int (ec23433_2402_1_1305 I A ec_h0 ec_h2 C n r u h ℓ hp c) ec23433_2402_1_70) (∀ (a : A) (i : I), @Eq.{1} Int (ec23433_2402_1_100 (ec23433_2402_1_548 I (ec23433_2402_1_43 I (ec23433_2402_1_1304 I A ec_h0 ec_h2 C n r u h ℓ hp c)) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.N I A C a i)) (ec23433_2402_1_1303 I A ec_h0 ec_h2 C n r u h ℓ hp c)) (ec23433_2402_1_100 (ec23433_2402_1_1305 I A ec_h0 ec_h2 C n r u h ℓ hp c) (ec23433_2402_1_1258 I A (ec23433_2402_1_1302 I A ec_h0 ec_h2 C n r u h ℓ hp c) a i))) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ) (he : Not (@Dvd.dvd.{0} Int Int.instDvd (@Nat.cast.{0} Int instNatCastInt ℓ) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.z I A C (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData.x I A u)))) (c : Int) ↦ @And.intro (@Ne.{1} Int (ec23433_2402_1_1305 I A ec_h0 ec_h2 C n r u h ℓ hp c) ec23433_2402_1_70) (∀ (a : A) (i : I), @Eq.{1} Int (ec23433_2402_1_100 (ec23433_2402_1_548 I (ec23433_2402_1_43 I (ec23433_2402_1_1304 I A ec_h0 ec_h2 C n r u h ℓ hp c)) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.N I A C a i)) (ec23433_2402_1_1303 I A ec_h0 ec_h2 C n r u h ℓ hp c)) (ec23433_2402_1_100 (ec23433_2402_1_1305 I A ec_h0 ec_h2 C n r u h ℓ hp c) (ec23433_2402_1_1258 I A (ec23433_2402_1_1302 I A ec_h0 ec_h2 C n r u h ℓ hp c) a i))) ((by (try delta Ne); exact (ec23433_2402_1_1282 I A ec_h0 ec_h2 C n r u h ℓ hp he))) fun (x : A) (x_1 : I) ↦ ec23433_2402_1_36 (ec23433_2402_1_548 I (ec23433_2402_1_43 I (ec23433_2402_1_1304 I A ec_h0 ec_h2 C n r u h ℓ hp c)) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.N I A C x x_1)) (ec23433_2402_1_1278 I A ec_h0 ec_h2 C n r u h ℓ hp) c

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1311 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (ℓ : Nat) {a₁ a₂ : ZMod (ec23433_2402_1_307 I A C ℓ)} (f : ZMod (ec23433_2402_1_307 I A C ℓ) → Prop), @Eq.{1} (ZMod (ec23433_2402_1_307 I A C ℓ)) a₁ a₂ → @Eq.{1} Prop (f a₁) (f a₂) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (ℓ : Nat) ↦ @ec23433_2402_1_1287 I A C ℓ

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1317 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (r : Real) (ℓ : Nat) {a : Int}, OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (ec23433_2402_1_622 I A C r ℓ) a → @LE.le.{0} Real Real.instLE (ec23433_2402_1_622 I A C r ℓ) (ec23433_2402_1_439 I A C r ℓ) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (ec23433_2402_1_439 I A C r ℓ) a :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (r : Real) (ℓ : Nat) ↦ @ec23433_2402_1_1293 I A C r ℓ

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1329 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ), Not (@Dvd.dvd.{0} Int Int.instDvd (@Nat.cast.{0} Int instNatCastInt ℓ) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.z I A C (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData.x I A u))) → ∀ (c : Int), And (@Ne.{1} Int (ec23433_2402_1_1305 I A ec_h0 ec_h2 C n r u h ℓ hp c) ec23433_2402_1_70) (∀ (a : A) (i : I), @Eq.{1} Int (ec23433_2402_1_100 (ec23433_2402_1_548 I (ec23433_2402_1_43 I (ec23433_2402_1_1304 I A ec_h0 ec_h2 C n r u h ℓ hp c)) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.N I A C a i)) (ec23433_2402_1_1303 I A ec_h0 ec_h2 C n r u h ℓ hp c)) (ec23433_2402_1_100 (ec23433_2402_1_1305 I A ec_h0 ec_h2 C n r u h ℓ hp c) (ec23433_2402_1_1258 I A (ec23433_2402_1_1302 I A ec_h0 ec_h2 C n r u h ℓ hp c) a i))) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ) (he : Not (@Dvd.dvd.{0} Int Int.instDvd (@Nat.cast.{0} Int instNatCastInt ℓ) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.z I A C (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData.x I A u)))) (c : Int) ↦ ec23433_2402_1_1308 I A ec_h0 ec_h2 C n r u h ℓ hp he c

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1333 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (ℓ : Nat) {a₁ a₂ : ZMod (ec23433_2402_1_307 I A C ℓ)} (f : ZMod (ec23433_2402_1_307 I A C ℓ) → Prop), @Eq.{1} (ZMod (ec23433_2402_1_307 I A C ℓ)) a₁ a₂ → @Eq.{1} Prop (f a₁) (f a₂) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (ℓ : Nat) ↦ @ec23433_2402_1_1311 I A C ℓ

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_1342 :
    (I A : Type) → (ec_h0 : Fintype.{0} I) → (ec_h2 : Fintype.{0} A) → (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) → (n r : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r → (ℓ : Nat) → Nat.Prime ℓ → Int → ZMod (ec23433_2402_1_307 I A C ℓ) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ) (c : Int) ↦ ec23433_2402_1_1325 I A ec_h0 ec_h2 C n r u h ℓ hp c

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_1343 :
    (I A : Type) → Fintype.{0} I → DecidableEq.{1} I → Fintype.{0} A → (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → (ℓ : Nat) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A → ZMod (ec23433_2402_1_307 I A C ℓ) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (ℓ : Nat) (i : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A) ↦ ec23433_2402_1_1332 I A C ℓ (ec23433_2402_1_1341 I A ec_h0 ec_h1 ec_h2 C u i)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_1344 :
    (I A : Type) → (ec_h0 : Fintype.{0} I) → DecidableEq.{1} I → (ec_h2 : Fintype.{0} A) → (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) → (n r : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r → (ℓ : Nat) → Nat.Prime ℓ → Int → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A → Int :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ) (c : Int) (i : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A) ↦ ec23433_2402_1_1328 I A ec_h0 ec_h1 ec_h2 C n r u h ℓ hp c i

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_1345 :
    (I A : Type) → (ec_h0 : Fintype.{0} I) → DecidableEq.{1} I → (ec_h2 : Fintype.{0} A) → (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) → (n r : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r → (ℓ : Nat) → Nat.Prime ℓ → Int → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A → ZMod (ec23433_2402_1_307 I A C ℓ) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ) (c : Int) (i : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A) ↦ ec23433_2402_1_1332 I A C ℓ (ec23433_2402_1_1344 I A ec_h0 ec_h1 ec_h2 C n r u h ℓ hp c i)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_1346 :
    (I A : Type) → (ec_h0 : Fintype.{0} I) → DecidableEq.{1} I → (ec_h2 : Fintype.{0} A) → (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) → (n r : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r → (ℓ : Nat) → Nat.Prime ℓ → Int → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A → Int :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ) (c : Int) (i : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A) ↦ ec23433_2402_1_107 (ec23433_2402_1_1344 I A ec_h0 ec_h1 ec_h2 C n r u h ℓ hp c i) (ec23433_2402_1_1341 I A ec_h0 ec_h1 ec_h2 C u i)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_1347 :
    (I A : Type) → (ec_h0 : Fintype.{0} I) → DecidableEq.{1} I → (ec_h2 : Fintype.{0} A) → (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) → (n r : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r → (ℓ : Nat) → Nat.Prime ℓ → Int → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A → ZMod (ec23433_2402_1_307 I A C ℓ) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ) (c : Int) (i : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A) ↦ ec23433_2402_1_1332 I A C ℓ (ec23433_2402_1_1346 I A ec_h0 ec_h1 ec_h2 C n r u h ℓ hp c i)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_1348 :
    (I A : Type) → (ec_h0 : Fintype.{0} I) → DecidableEq.{1} I → (ec_h2 : Fintype.{0} A) → (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) → (n r : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r → (ℓ : Nat) → Nat.Prime ℓ → Int → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A → ZMod (ec23433_2402_1_1331 I A C ℓ) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ) (c : Int) (i : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A) ↦ @HSub.hSub.{0, 0, 0} (ZMod (ec23433_2402_1_1331 I A C ℓ)) (ZMod (ec23433_2402_1_1331 I A C ℓ)) (ZMod (ec23433_2402_1_1331 I A C ℓ)) (@instHSub.{0} (ZMod (ec23433_2402_1_1331 I A C ℓ)) (@SubNegMonoid.toSub.{0} (ZMod (ec23433_2402_1_1331 I A C ℓ)) (@AddGroup.toSubNegMonoid.{0} (ZMod (ec23433_2402_1_1331 I A C ℓ)) (ec23433_2402_1_1330 I A C ℓ)))) (ec23433_2402_1_1345 I A ec_h0 ec_h1 ec_h2 C n r u h ℓ hp c i) (ec23433_2402_1_1343 I A ec_h0 ec_h1 ec_h2 C u ℓ i)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_1349 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Nat → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (r : Real) (ℓ : Nat) ↦ ec23433_2402_1_1318 I A C r ℓ

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1350 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (r : Real) (ℓ : Nat) {a : Int}, OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (ec23433_2402_1_622 I A C r ℓ) a → @LE.le.{0} Real Real.instLE (ec23433_2402_1_622 I A C r ℓ) (ec23433_2402_1_439 I A C r ℓ) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (ec23433_2402_1_439 I A C r ℓ) a :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (r : Real) (ℓ : Nat) ↦ @ec23433_2402_1_1317 I A C r ℓ

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_1352 :
    (I A : Type) → (ec_h0 : Fintype.{0} I) → DecidableEq.{1} I → (ec_h2 : Fintype.{0} A) → (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) → (n r : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r → (ℓ : Nat) → Nat.Prime ℓ → Int → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A → Int :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ) (c : Int) ↦ ec23433_2402_1_1328 I A ec_h0 ec_h1 ec_h2 C n r u h ℓ hp c

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_1353 :
    (I A : Type) → (ec_h0 : Fintype.{0} I) → (ec_h2 : Fintype.{0} A) → (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) → (n r : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r → (ℓ : Nat) → Nat.Prime ℓ → A → I → Int :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ) (a : A) (i : I) ↦ ec23433_2402_1_1194 I A ec_h0 ec_h2 C n r u h ℓ hp (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.N I A C a i)

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_ChartBound
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Integer Jacobian estimate from absence of gluing seeds

A counterexample on a family of charts over the rationals yields a seed
with explicit degree and height bounds.
-/

namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Charts

open OAI.NumberTheory.Vojta.Geometry.Jacobian OAI.NumberTheory.Transcendence.Arith MvPolynomial
open Real (exp)

section
variable {n c H : ℝ}

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] {C : Frame I A}

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_134 :
    (I A : Type) → Fintype.{0} I → Fintype.{0} A → Fintype.{0} (OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index.instFintype I A ec_h0 ec_h2

end

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts
end


