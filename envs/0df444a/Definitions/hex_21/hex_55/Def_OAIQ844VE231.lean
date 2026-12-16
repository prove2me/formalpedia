-- Prove2me | Definitions.hex_21.hex_55.Def_OAIQ844VE231
-- name    : OAIQ844VE231
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T18:52:53.137797+00:00
-- url     : https://prove2.me/theorems/21559826-8f45-51b5-ac46-ed7c3348d527
-- title:
--   Definitions bundle OAIQ844VE231 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 343 declarations of OpenAI's Lean: 3 definitions and 340 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_2125`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_2219`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1919_1_385`.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_ArchimedeanGain`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ArchimedeanGain.lean), [`EffectiveVojta_Jacobian_ChartCertificate`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ChartCertificate.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE217`, `OAIQ844VE218`, `OAIQ844VE219` and `OAIQ844VE222` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE248` and `OAIQ844VE249`.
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
import Definitions.hex_37.hex_fd.Def_OAIQ844VE217
import Definitions.hex_e6.hex_9d.Def_OAIQ844VE218
import Definitions.hex_f9.hex_55.Def_OAIQ844VE219
import Definitions.hex_3f.hex_a1.Def_OAIQ844VE222

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_ArchimedeanGain
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0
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
@[reducible] noncomputable def ec1702_3440_1_2125 :
    Nat :=
  Nat.add ec1702_3440_1_1325 ec1702_3440_1_1385

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2219 :
    Nat :=
  ec1702_3440_1_147 ec1702_3440_1_2125

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4515 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec1702_3440_1_1234 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec1702_3440_1_331 I A C)) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true (ec1702_3440_1_1234 n) (ec1702_3440_1_331 I A C) (ec1702_3440_1_508 I A ec_h0 ec_h2 C n H h) (ec1702_3440_1_4503 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4654 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) n (ec1702_3440_1_1315 n)) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ (ec1702_3440_1_1424 n).1 (ec1702_3440_1_4498 I A ec_h0 ec_h2 C n H h) (ec1702_3440_1_4509 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4656 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec1702_3440_1_331 I A C) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec1702_3440_1_331 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true n)) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_1143 I A C n (ec1702_3440_1_673 I A C n (ec1702_3440_1_4514 I A ec_h0 ec_h2 C n H h) (ec1702_3440_1_4498 I A ec_h0 ec_h2 C n H h))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4660 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec1702_3440_1_166 n) (ec1702_3440_1_1412 I A C))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec1702_3440_1_166 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec1702_3440_1_1412 I A C))) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ (ec1702_3440_1_1644 I A C n).2.2.2.2.2.2.2.2.2.2.1 (ec1702_3440_1_4658 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4661 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec1702_3440_1_1412 I A C) (ec1702_3440_1_1315 n)) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_2208 I A C n (ec1702_3440_1_4517 I A ec_h0 ec_h2 C n H h) (ec1702_3440_1_4509 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4822 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4379 I A C n) (ec1702_3440_1_1373 n) ec1702_3440_1_2247 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4379 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec1702_3440_1_60 n) (ec1702_3440_1_1373 n)) (Nat.add ec1702_3440_1_2312 ec1702_3440_1_2247) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4381 I A C n (ec1702_3440_1_60 n) (ec1702_3440_1_1373 n) ec1702_3440_1_2312 ec1702_3440_1_2247 (ec1702_3440_1_4775 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4835 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13968) ec1702_3440_1_1735 (ec1702_3440_1_4363 I A C n)) (ec1702_3440_1_1373 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_1735 ec1702_3440_1_1080) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4378 I A C n ec1702_3440_1_1080 (ec1702_3440_1_1373 n) (ec1702_3440_1_3644 n) (ec1702_3440_1_4776 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4851 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4219 I A C n) (Nat.add ec1702_3440_1_2103 ec1702_3440_1_2355) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_4233 I A C n (ec1702_3440_1_1296 n) (ec1702_3440_1_502 I A C) ec1702_3440_1_2103 ec1702_3440_1_2355 (ec1702_3440_1_4226 I A C n ec1702_3440_1_1062 (ec1702_3440_1_1296 n) (ec1702_3440_1_3570 n) (ec1702_3440_1_4713 I A C n)) (ec1702_3440_1_4677 I A C n) (ec1702_3440_1_4515 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4884 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13968) ec1702_3440_1_1735 (ec1702_3440_1_4363 I A C n)) (ec1702_3440_1_2048 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_1735 ec1702_3440_1_969) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4378 I A C n ec1702_3440_1_969 (ec1702_3440_1_2048 n) ec1702_3440_1_3285 (ec1702_3440_1_4834 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4889 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4219 I A C n) (Nat.mul (Nat.succ (nat_lit 511)) ec1702_3440_1_3188) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_4237 I A C n ec1702_3440_1_3188 Bool.false (nat_lit 511) (ec1702_3440_1_4851 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4914 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4556 I A C n) (ec1702_3440_1_2002 I A C n) ec1702_3440_1_2842 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4556 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec1702_3440_1_3306 I A C n) (ec1702_3440_1_2002 I A C n)) (Nat.add ec1702_3440_1_2800 ec1702_3440_1_2842) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4568 I A C n (ec1702_3440_1_3306 I A C n) (ec1702_3440_1_2002 I A C n) ec1702_3440_1_2800 ec1702_3440_1_2842 (ec1702_3440_1_4791 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4921 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4556 I A C n) (ec1702_3440_1_3304 I A C n) ec1702_3440_1_2292 → @Eq.{1} Real (ec1702_3440_1_3306 I A C n) (ec1702_3440_1_3304 I A C n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4556 I A C n) (Nat.add ec1702_3440_1_2795 ec1702_3440_1_2292) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4566 I A C n (ec1702_3440_1_3306 I A C n) (ec1702_3440_1_3304 I A C n) ec1702_3440_1_2795 ec1702_3440_1_2292 (ec1702_3440_1_4793 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4924 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4466 I A C n) (ec1702_3440_1_1851 I A C n) ec1702_3440_1_2628 → @Eq.{1} Real (ec1702_3440_1_1851 I A C n) (ec1702_3440_1_1871 I A C n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4466 I A C n) (Nat.add ec1702_3440_1_2709 ec1702_3440_1_2628) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4470 I A C n (ec1702_3440_1_1871 I A C n) (ec1702_3440_1_1851 I A C n) ec1702_3440_1_2709 ec1702_3440_1_2628 (ec1702_3440_1_4843 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4938 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13968) ec1702_3440_1_1735 (ec1702_3440_1_4363 I A C n)) ec1702_3440_1_182 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_1735 ec1702_3440_1_796) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4378 I A C n ec1702_3440_1_796 ec1702_3440_1_182 ec1702_3440_1_3106 (ec1702_3440_1_4886 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4973 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4379 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec1702_3440_1_182) (Nat.mul (nat_lit 256) ec1702_3440_1_2098) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4383 I A C n ec1702_3440_1_182 ec1702_3440_1_2098 (nat_lit 256) (ec1702_3440_1_4938 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4981 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13968) ec1702_3440_1_1735 (ec1702_3440_1_4363 I A C n)) ec1702_3440_1_167 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_1735 ec1702_3440_1_501) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4378 I A C n ec1702_3440_1_501 ec1702_3440_1_167 ec1702_3440_1_2939 (ec1702_3440_1_4939 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5011 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4466 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec1702_3440_1_1494 I A C)) ec1702_3440_1_2751 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4466 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec1702_3440_1_292 n) (ec1702_3440_1_1494 I A C))) (Nat.add ec1702_3440_1_2684 ec1702_3440_1_2751) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4473 I A C n (ec1702_3440_1_292 n) (ec1702_3440_1_1494 I A C) ec1702_3440_1_2684 ec1702_3440_1_2751 (ec1702_3440_1_4952 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5036 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4076 I A C n) (Nat.add (nat_lit 0) ec1702_3440_1_1053) Bool.true :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_4080 I A C n OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec1702_3440_1_3306 I A C n) (nat_lit 0) ec1702_3440_1_1053 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec1702_3440_1_4076 I A C n)) (ec1702_3440_1_4075 I A C n ec1702_3440_1_235 (ec1702_3440_1_3306 I A C n) (ec1702_3440_1_3681 I A C n) (ec1702_3440_1_4476 I A C n)) (ec1702_3440_1_4891 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5045 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4379 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec1702_3440_1_292 n) (ec1702_3440_1_1494 I A C))) (Nat.add ec1702_3440_1_2416 ec1702_3440_1_2551) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4385 I A C n (ec1702_3440_1_292 n) (ec1702_3440_1_1494 I A C) ec1702_3440_1_2416 ec1702_3440_1_2551 (ec1702_3440_1_4376 I A C n ec1702_3440_1_1340 (ec1702_3440_1_292 n) (ec1702_3440_1_3928 n) (ec1702_3440_1_4734 I A C n)) (ec1702_3440_1_4376 I A C n ec1702_3440_1_1446 (ec1702_3440_1_1494 I A C) (ec1702_3440_1_4087 I A C n) (ec1702_3440_1_4704 I A C n))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5048 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4556 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec1702_3440_1_2596 I A C n))) (Nat.mul (nat_lit 8) ec1702_3440_1_2772) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4565 I A C n (ec1702_3440_1_2596 I A C n) ec1702_3440_1_2772 (nat_lit 8) (ec1702_3440_1_4957 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5049 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4219 I A C n) (Nat.add ec1702_3440_1_2383 ec1702_3440_1_3215) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_4925 I A C n (ec1702_3440_1_4656 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5053 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4076 I A C n) ec1702_3440_1_2951 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4076 I A C n) (Nat.add ec1702_3440_1_1180 ec1702_3440_1_2951) (Bool.or Bool.true Bool.true) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_4081 I A C n ec1702_3440_1_1180 ec1702_3440_1_2951 Bool.true Bool.true (ec1702_3440_1_5036 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5060 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13968) ec1702_3440_1_1735 (ec1702_3440_1_4363 I A C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec1702_3440_1_1342) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_1735 ec1702_3440_1_267) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4376 I A C n ec1702_3440_1_267 ec1702_3440_1_1342 ec1702_3440_1_1872 (ec1702_3440_1_5024 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5075 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4219 I A C n) (Nat.mul (Nat.succ (nat_lit 255)) ec1702_3440_1_3596) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_4237 I A C n ec1702_3440_1_3596 Bool.false (nat_lit 255) (ec1702_3440_1_5049 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5087 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4379 I A C n) (ec1702_3440_1_1871 I A C n) ec1702_3440_1_2506 → @Eq.{1} Real (ec1702_3440_1_1871 I A C n) (ec1702_3440_1_1730 I A C n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4379 I A C n) (Nat.add ec1702_3440_1_3337 ec1702_3440_1_2506) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4384 I A C n (ec1702_3440_1_1730 I A C n) (ec1702_3440_1_1871 I A C n) ec1702_3440_1_3337 ec1702_3440_1_2506 (ec1702_3440_1_5045 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5097 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13968) ec1702_3440_1_1735 (ec1702_3440_1_4363 I A C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec1702_3440_1_1332) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_1735 ec1702_3440_1_129) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4376 I A C n ec1702_3440_1_129 ec1702_3440_1_1332 ec1702_3440_1_797 (ec1702_3440_1_5059 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5100 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4379 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec1702_3440_1_1342)) (Nat.mul (nat_lit 594) ec1702_3440_1_1930) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4386 I A C n ec1702_3440_1_1342 ec1702_3440_1_1930 (nat_lit 594) (ec1702_3440_1_5060 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5108 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4466 I A C n) (ec1702_3440_1_3787 I A C n) ec1702_3440_1_2111 → @LT.lt.{0} Real Real.instLT (ec1702_3440_1_1851 I A C n) (ec1702_3440_1_3787 I A C n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4466 I A C n) (Nat.add ec1702_3440_1_2639 ec1702_3440_1_2111) Bool.true :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4467 I A C n (ec1702_3440_1_1851 I A C n) (ec1702_3440_1_3787 I A C n) ec1702_3440_1_2639 ec1702_3440_1_2111 (ec1702_3440_1_5042 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5119 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4219 I A C n) (Nat.add ec1702_3440_1_3145 ec1702_3440_1_2507) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_4994 I A C n (ec1702_3440_1_2338 I A C n (ec1702_3440_1_4661 I A ec_h0 ec_h2 C n H h))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5120 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4219 I A C n) ec1702_3440_1_3592 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4219 I A C n) (Nat.add ec1702_3440_1_3615 ec1702_3440_1_3592) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_4240 I A C n ec1702_3440_1_3615 ec1702_3440_1_3592 Bool.false Bool.false (ec1702_3440_1_5075 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5138 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4556 I A C n) (ec1702_3440_1_1799 I A C n) ec1702_3440_1_2260 → @LT.lt.{0} Real Real.instLT (ec1702_3440_1_2651 I A C n) (ec1702_3440_1_1799 I A C n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4556 I A C n) (Nat.add ec1702_3440_1_2796 ec1702_3440_1_2260) Bool.true :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4563 I A C n (ec1702_3440_1_2651 I A C n) (ec1702_3440_1_1799 I A C n) ec1702_3440_1_2796 ec1702_3440_1_2260 (ec1702_3440_1_5048 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5150 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4379 I A C n) (ec1702_3440_1_60 n) ec1702_3440_1_2312 → @LE.le.{0} Real Real.instLE ec1702_3440_1_1332 (ec1702_3440_1_60 n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4379 I A C n) (Nat.add ec1702_3440_1_1875 ec1702_3440_1_2312) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4380 I A C n ec1702_3440_1_1332 (ec1702_3440_1_60 n) ec1702_3440_1_1875 ec1702_3440_1_2312 (ec1702_3440_1_5097 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5151 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4379 I A C n) ec1702_3440_1_291 ec1702_3440_1_2193 → @LE.le.{0} Real Real.instLE ec1702_3440_1_1395 ec1702_3440_1_291 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4379 I A C n) (Nat.add ec1702_3440_1_1976 ec1702_3440_1_2193) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4380 I A C n ec1702_3440_1_1395 ec1702_3440_1_291 ec1702_3440_1_1976 ec1702_3440_1_2193 (ec1702_3440_1_5100 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5167 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4219 I A C n) (Nat.mul (Nat.succ (nat_lit 255)) ec1702_3440_1_3580) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_4237 I A C n ec1702_3440_1_3580 Bool.false (nat_lit 255) (ec1702_3440_1_5119 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5186 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4556 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec1702_3440_1_2335 I A C n)) (Nat.mul (nat_lit 8) ec1702_3440_1_2728) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec1702_3440_1_4556 I A C n) (ec1702_3440_1_2335 I A C n) ec1702_3440_1_2728 (nat_lit 8) (ec1702_3440_1_5092 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5190 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4466 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec1702_3440_1_60 n))) ec1702_3440_1_2566 :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec1702_3440_1_4466 I A C n) (ec1702_3440_1_60 n) ec1702_3440_1_2566 (ec1702_3440_1_5121 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5191 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4466 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec1702_3440_1_60 n))) (Nat.mul (nat_lit 10) ec1702_3440_1_2559) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4475 I A C n (ec1702_3440_1_60 n) ec1702_3440_1_2559 (nat_lit 10) (ec1702_3440_1_5123 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5193 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4466 I A C n) ec1702_3440_1_1401 ec1702_3440_1_2299 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4466 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec1702_3440_1_60 n) ec1702_3440_1_1401) (Nat.add ec1702_3440_1_2566 ec1702_3440_1_2299) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4474 I A C n (ec1702_3440_1_60 n) ec1702_3440_1_1401 ec1702_3440_1_2566 ec1702_3440_1_2299 (ec1702_3440_1_5121 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5194 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4556 I A C n) (ec1702_3440_1_2708 I A C n) ec1702_3440_1_2379 → @Eq.{1} Real (ec1702_3440_1_2708 I A C n) (ec1702_3440_1_2335 I A C n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4556 I A C n) (Nat.add ec1702_3440_1_2706 ec1702_3440_1_2379) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4564 I A C n (ec1702_3440_1_2335 I A C n) (ec1702_3440_1_2708 I A C n) ec1702_3440_1_2706 ec1702_3440_1_2379 (ec1702_3440_1_5093 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5210 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_2847 I A C n) (Nat.add ec1702_3440_1_1840 ec1702_3440_1_2281) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_5012 I A ec_h0 ec_h2 C n H h (ec1702_3440_1_2860 I A C n ec1702_3440_1_2192 Bool.false (nat_lit 8191) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec1702_3440_1_2847 I A C n) (ec1702_3440_1_1010 I A C n) (ec1702_3440_1_1165 I A C n) ec1702_3440_1_1703 ec1702_3440_1_1089 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec1702_3440_1_2847 I A C n) (ec1702_3440_1_502 I A C) (ec1702_3440_1_60 n) ec1702_3440_1_900 ec1702_3440_1_1185 (ec1702_3440_1_2852 I A C n ec1702_3440_1_133 (ec1702_3440_1_502 I A C) ec1702_3440_1_749 (ec1702_3440_1_4011 I A C n)) (ec1702_3440_1_2852 I A C n ec1702_3440_1_399 (ec1702_3440_1_60 n) (ec1702_3440_1_2261 I A C n) (ec1702_3440_1_2851 I A C n))) (ec1702_3440_1_2856 I A C n ec1702_3440_1_242 (ec1702_3440_1_1165 I A C n) (ec1702_3440_1_1483 I A C) (ec1702_3440_1_3770 I A C n)) (ec1702_3440_1_4656 I A ec_h0 ec_h2 C n H h)))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5222 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_2637 I A C n) (Nat.add ec1702_3440_1_1558 ec1702_3440_1_1583) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_5115 I A ec_h0 ec_h2 C n H h (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec1702_3440_1_2637 I A C n) ec1702_3440_1_1465 Bool.false (nat_lit 63) (ec1702_3440_1_2655 I A C n (ec1702_3440_1_1296 n) (ec1702_3440_1_502 I A C) ec1702_3440_1_937 ec1702_3440_1_817 (ec1702_3440_1_2626 I A C n ec1702_3440_1_283 (ec1702_3440_1_1296 n) (ec1702_3440_1_1453 I A C) (ec1702_3440_1_2622 I A C n)) (ec1702_3440_1_2634 I A C n ec1702_3440_1_149 (ec1702_3440_1_502 I A C) ec1702_3440_1_709 (ec1702_3440_1_3662 I A C n)) (ec1702_3440_1_4515 I A ec_h0 ec_h2 C n H h)))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5240 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4379 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec1702_3440_1_1494 I A C) (ec1702_3440_1_2048 n)) (Nat.add ec1702_3440_1_2572 ec1702_3440_1_2159) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4381 I A C n (ec1702_3440_1_1494 I A C) (ec1702_3440_1_2048 n) ec1702_3440_1_2572 ec1702_3440_1_2159 (ec1702_3440_1_4378 I A C n ec1702_3440_1_1446 (ec1702_3440_1_1494 I A C) (ec1702_3440_1_4087 I A C n) (ec1702_3440_1_4704 I A C n)) (ec1702_3440_1_4884 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5246 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4466 I A C n) (ec1702_3440_1_292 n) ec1702_3440_1_2680 → @Eq.{1} Real (ec1702_3440_1_292 n) (ec1702_3440_1_176 n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4466 I A C n) (Nat.add ec1702_3440_1_2566 ec1702_3440_1_2680) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4470 I A C n (ec1702_3440_1_176 n) (ec1702_3440_1_292 n) ec1702_3440_1_2566 ec1702_3440_1_2680 (ec1702_3440_1_5190 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5247 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4466 I A C n) (ec1702_3440_1_1296 n) ec1702_3440_1_2513 → @Eq.{1} Real (ec1702_3440_1_1296 n) (ec1702_3440_1_271 n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4466 I A C n) (Nat.add ec1702_3440_1_2638 ec1702_3440_1_2513) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4470 I A C n (ec1702_3440_1_271 n) (ec1702_3440_1_1296 n) ec1702_3440_1_2638 ec1702_3440_1_2513 (ec1702_3440_1_5191 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5253 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @Eq.{1} Real (ec1702_3440_1_1494 I A C) (ec1702_3440_1_694 I A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4466 I A C n) (Nat.add ec1702_3440_1_2840 ec1702_3440_1_2766) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4470 I A C n (ec1702_3440_1_694 I A C) (ec1702_3440_1_1494 I A C) ec1702_3440_1_2840 ec1702_3440_1_2766 (ec1702_3440_1_4475 I A C n (ec1702_3440_1_502 I A C) ec1702_3440_1_2799 (nat_lit 3) (ec1702_3440_1_4463 I A C n ec1702_3440_1_1701 (ec1702_3440_1_502 I A C) (ec1702_3440_1_4420 I A C n) (ec1702_3440_1_4711 I A C n))) (ec1702_3440_1_4464 I A C n ec1702_3440_1_1599 (ec1702_3440_1_1494 I A C) (ec1702_3440_1_4407 I A C n) (ec1702_3440_1_4736 I A C n))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5254 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4466 I A C n) (Nat.add ec1702_3440_1_2840 ec1702_3440_1_2766) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5253 I A C n (ec1702_3440_1_1245 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5265 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → @LE.le.{0} Real Real.instLE ec1702_3440_1_490 (ec1702_3440_1_861 I A C) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 9012) ec1702_3440_1_400 (ec1702_3440_1_2322 I A C n) (Nat.add ec1702_3440_1_1558 ec1702_3440_1_1583) ec1702_3440_1_490 (ec1702_3440_1_861 I A C) (Nat.mul (nat_lit 2125) ec1702_3440_1_572) (Nat.mul (nat_lit 64) ec1702_3440_1_836) (ec1702_3440_1_2656 I A C n ec1702_3440_1_306 ec1702_3440_1_572 (nat_lit 2125) (ec1702_3440_1_2634 I A C n (nat_lit 1) ec1702_3440_1_306 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9012)) (ec1702_3440_1_3893 I A C n))) (ec1702_3440_1_2652 I A C n (ec1702_3440_1_502 I A C) ec1702_3440_1_836 (nat_lit 64) (ec1702_3440_1_2626 I A C n ec1702_3440_1_149 (ec1702_3440_1_502 I A C) ec1702_3440_1_709 (ec1702_3440_1_3662 I A C n))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (ec1702_3440_1_5222 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5267 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4466 I A C n) (ec1702_3440_1_502 I A C) ec1702_3440_1_2798 → @LE.le.{0} Real Real.instLE (ec1702_3440_1_1296 n) (ec1702_3440_1_502 I A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4466 I A C n) (Nat.add ec1702_3440_1_2516 ec1702_3440_1_2798) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4468 I A C n (ec1702_3440_1_1296 n) (ec1702_3440_1_502 I A C) ec1702_3440_1_2516 ec1702_3440_1_2798 (ec1702_3440_1_5215 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5287 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4556 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec1702_3440_1_3306 I A C n) (ec1702_3440_1_2002 I A C n)) (Nat.add ec1702_3440_1_2800 ec1702_3440_1_2842) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4914 I A C n (ec1702_3440_1_4558 I A C n ec1702_3440_1_1734 (ec1702_3440_1_2002 I A C n) (ec1702_3440_1_4525 I A C n) (ec1702_3440_1_4701 I A C n))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5294 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_2748 I A C) (Nat.add ec1702_3440_1_856 ec1702_3440_1_1121) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec1702_3440_1_2748 I A C) ec1702_3440_1_490 (ec1702_3440_1_861 I A C) ec1702_3440_1_856 ec1702_3440_1_1121 (ec1702_3440_1_2776 I A C ec1702_3440_1_306 ec1702_3440_1_575 (nat_lit 2125) (ec1702_3440_1_2750 I A C (nat_lit 1) ec1702_3440_1_306 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 175376)) (ec1702_3440_1_3967 I A C))) (ec1702_3440_1_2787 I A C (ec1702_3440_1_502 I A C) ec1702_3440_1_928 (nat_lit 64) (ec1702_3440_1_2762 I A C ec1702_3440_1_231 (ec1702_3440_1_502 I A C) (ec1702_3440_1_2019 I A C) (ec1702_3440_1_2760 I A C))) (ec1702_3440_1_5265 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5298 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4466 I A C n) (Nat.mul (Nat.succ (nat_lit 127)) ec1702_3440_1_3525) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4472 I A C n ec1702_3440_1_3525 Bool.false (nat_lit 127) (ec1702_3440_1_5254 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5299 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4556 I A C n) (ec1702_3440_1_1526 I A C) ec1702_3440_1_2866 → @Eq.{1} Real (ec1702_3440_1_1964 I A C) (ec1702_3440_1_1526 I A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4556 I A C n) (Nat.add ec1702_3440_1_2669 ec1702_3440_1_2866) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4566 I A C n (ec1702_3440_1_1964 I A C) (ec1702_3440_1_1526 I A C) ec1702_3440_1_2669 ec1702_3440_1_2866 (ec1702_3440_1_5228 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5301 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_2748 I A C) (Nat.mul (Nat.succ (nat_lit 19)) ec1702_3440_1_1543) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_2780 I A C ec1702_3440_1_1543 Bool.false (nat_lit 19) (ec1702_3440_1_5294 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5307 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_2748 I A C) ec1702_3440_1_1629 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_2748 I A C) (Nat.add ec1702_3440_1_1634 ec1702_3440_1_1629) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec1702_3440_1_2748 I A C) ec1702_3440_1_1634 ec1702_3440_1_1629 Bool.false Bool.false (ec1702_3440_1_5301 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5320 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_2847 I A C n) (Nat.add ec1702_3440_1_932 ec1702_3440_1_1138) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_2878 I A C n ec1702_3440_1_490 (ec1702_3440_1_861 I A C) ec1702_3440_1_932 ec1702_3440_1_1138 (ec1702_3440_1_3074 I A C n (nat_lit 2125) (ec1702_3440_1_4245 I A C n)) (ec1702_3440_1_2869 I A C n (ec1702_3440_1_502 I A C) ec1702_3440_1_1017 (nat_lit 64) (ec1702_3440_1_2856 I A C n ec1702_3440_1_133 (ec1702_3440_1_502 I A C) ec1702_3440_1_749 (ec1702_3440_1_4011 I A C n))) (ec1702_3440_1_5265 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5326 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_2847 I A C n) (Nat.mul (Nat.succ (nat_lit 127)) ec1702_3440_1_1601) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_2860 I A C n ec1702_3440_1_1601 Bool.false (nat_lit 127) (ec1702_3440_1_5320 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5334 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_2847 I A C n) ec1702_3440_1_3043 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_2847 I A C n) (Nat.add ec1702_3440_1_1714 ec1702_3440_1_3043) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_2884 I A C n ec1702_3440_1_1714 ec1702_3440_1_3043 Bool.false Bool.false (ec1702_3440_1_5326 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5337 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4466 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec1702_3440_1_182) (Nat.mul (nat_lit 256) ec1702_3440_1_2426) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4469 I A C n ec1702_3440_1_182 ec1702_3440_1_2426 (nat_lit 256) (ec1702_3440_1_5280 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5347 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_2748 I A C) (Nat.add ec1702_3440_1_1634 ec1702_3440_1_1629) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_5307 I A ec_h0 ec_h2 C n H h (ec1702_3440_1_2780 I A C ec1702_3440_1_1529 Bool.false (nat_lit 63) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec1702_3440_1_2748 I A C) (ec1702_3440_1_853 I A C) (ec1702_3440_1_1495 I A C) ec1702_3440_1_1076 ec1702_3440_1_822 (ec1702_3440_1_2776 I A C (ec1702_3440_1_502 I A C) ec1702_3440_1_920 (nat_lit 20) (ec1702_3440_1_2750 I A C ec1702_3440_1_231 (ec1702_3440_1_502 I A C) (ec1702_3440_1_2019 I A C) (ec1702_3440_1_2760 I A C))) (ec1702_3440_1_2762 I A C ec1702_3440_1_17 (ec1702_3440_1_1495 I A C) ec1702_3440_1_783 (ec1702_3440_1_3729 I A C)) (ec1702_3440_1_1244 I A C)))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5363 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4379 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec1702_3440_1_60 n) (ec1702_3440_1_1373 n)) (Nat.add ec1702_3440_1_2312 ec1702_3440_1_2247) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4822 I A C n (ec1702_3440_1_4835 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5371 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → @LE.le.{0} Real Real.instLE ec1702_3440_1_447 (ec1702_3440_1_1568 I A C) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 175376) ec1702_3440_1_393 (ec1702_3440_1_2535 I A C) (Nat.add ec1702_3440_1_1634 ec1702_3440_1_1629) ec1702_3440_1_447 (ec1702_3440_1_1568 I A C) (Nat.mul (nat_lit 10625) ec1702_3440_1_510) (Nat.mul (nat_lit 16) ec1702_3440_1_793) (ec1702_3440_1_2787 I A C ec1702_3440_1_306 ec1702_3440_1_510 (nat_lit 10625) (ec1702_3440_1_2762 I A C (nat_lit 1) ec1702_3440_1_306 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 175376)) (ec1702_3440_1_3967 I A C))) (ec1702_3440_1_2776 I A C (ec1702_3440_1_1495 I A C) ec1702_3440_1_793 (nat_lit 16) (ec1702_3440_1_2750 I A C ec1702_3440_1_17 (ec1702_3440_1_1495 I A C) ec1702_3440_1_783 (ec1702_3440_1_3729 I A C))) (nat_lit 3) (@Eq.refl.{1} Bool Bool.true) Bool.false (ec1702_3440_1_5347 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5383 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4466 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec1702_3440_1_167)) (Nat.mul (nat_lit 1) ec1702_3440_1_2368) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4475 I A C n ec1702_3440_1_167 ec1702_3440_1_2368 (nat_lit 1) (ec1702_3440_1_5355 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5385 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4556 I A C n) (ec1702_3440_1_331 I A C) ec1702_3440_1_2051 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4556 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec1702_3440_1_1108 I A C n) (ec1702_3440_1_331 I A C)) (Nat.add ec1702_3440_1_2612 ec1702_3440_1_2051) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4568 I A C n (ec1702_3440_1_1108 I A C n) (ec1702_3440_1_331 I A C) ec1702_3440_1_2612 ec1702_3440_1_2051 (ec1702_3440_1_5339 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5387 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4556 I A C n) (ec1702_3440_1_2378 I A C n) ec1702_3440_1_2744 → @LT.lt.{0} Real Real.instLT (ec1702_3440_1_1108 I A C n) (ec1702_3440_1_2378 I A C n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4556 I A C n) (Nat.add ec1702_3440_1_2640 ec1702_3440_1_2744) Bool.true :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4563 I A C n (ec1702_3440_1_1108 I A C n) (ec1702_3440_1_2378 I A C n) ec1702_3440_1_2640 ec1702_3440_1_2744 (ec1702_3440_1_5341 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5390 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @Eq.{1} Real (ec1702_3440_1_1871 I A C n) (ec1702_3440_1_1730 I A C n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4379 I A C n) (Nat.add ec1702_3440_1_3337 ec1702_3440_1_2506) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5087 I A C n (ec1702_3440_1_4378 I A C n ec1702_3440_1_1390 (ec1702_3440_1_1871 I A C n) (ec1702_3440_1_3973 n) (ec1702_3440_1_4723 I A C n))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5403 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @Eq.{1} Real (ec1702_3440_1_2889 I A C n) (ec1702_3440_1_1564 I A C (ec1702_3440_1_2048 n)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4379 I A C n) (Nat.add ec1702_3440_1_2662 ec1702_3440_1_3269) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4388 I A C n (ec1702_3440_1_2889 I A C n) (ec1702_3440_1_1564 I A C (ec1702_3440_1_2048 n)) ec1702_3440_1_2662 ec1702_3440_1_3269 (ec1702_3440_1_4376 I A C n ec1702_3440_1_1591 (ec1702_3440_1_2889 I A C n) (ec1702_3440_1_4203 I A C n) (ec1702_3440_1_4644 I A C n)) (ec1702_3440_1_5240 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5410 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4466 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec1702_3440_1_292 n) (ec1702_3440_1_1494 I A C))) (Nat.add ec1702_3440_1_2684 ec1702_3440_1_2751) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5011 I A C n (ec1702_3440_1_4463 I A C n ec1702_3440_1_1599 (ec1702_3440_1_1494 I A C) (ec1702_3440_1_4407 I A C n) (ec1702_3440_1_4736 I A C n))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5414 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_3038 I A C) (Nat.add ec1702_3440_1_803 ec1702_3440_1_1106) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec1702_3440_1_3038 I A C) ec1702_3440_1_447 (ec1702_3440_1_1568 I A C) ec1702_3440_1_803 ec1702_3440_1_1106 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec1702_3440_1_3038 I A C) ec1702_3440_1_306 ec1702_3440_1_611 (nat_lit 10625) (ec1702_3440_1_3044 I A C (nat_lit 1) ec1702_3440_1_306 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 42628)) (ec1702_3440_1_4109 I A C))) (ec1702_3440_1_3058 I A C (ec1702_3440_1_1495 I A C) ec1702_3440_1_936 (nat_lit 16) (ec1702_3440_1_3040 I A C ec1702_3440_1_192 (ec1702_3440_1_1495 I A C) (ec1702_3440_1_2120 I A C) (ec1702_3440_1_3037 I A C))) (ec1702_3440_1_5371 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5420 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_3038 I A C) ec1702_3440_1_1573 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_3038 I A C) (Nat.add ec1702_3440_1_1539 ec1702_3440_1_1573) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec1702_3440_1_3038 I A C) ec1702_3440_1_1539 ec1702_3440_1_1573 Bool.false Bool.false (ec1702_3440_1_5414 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5422 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec1702_3440_1_1234 n) ec1702_3440_1_495 → False :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec1702_3440_1_1234 n) ec1702_3440_1_495) (ec1702_3440_1_1296 n) ec1702_3440_1_1720 (ec1702_3440_1_218 (nat_lit 33) (ec1702_3440_1_1234 n) ec1702_3440_1_306 (ec1702_3440_1_4503 I A ec_h0 ec_h2 C n H h)) (ec1702_3440_1_5372 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5424 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → @LT.lt.{0} Real Real.instLT ec1702_3440_1_495 (ec1702_3440_1_1234 n) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec1702_3440_1_1234 n) ec1702_3440_1_495 (ec1702_3440_1_5422 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5427 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4466 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec1702_3440_1_182) ec1702_3440_1_2406 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4466 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec1702_3440_1_308 ec1702_3440_1_182)) (Nat.add ec1702_3440_1_2412 ec1702_3440_1_2406) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4473 I A C n ec1702_3440_1_308 ec1702_3440_1_182 ec1702_3440_1_2412 ec1702_3440_1_2406 (ec1702_3440_1_5383 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5436 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4466 I A C n) ec1702_3440_1_1332 ec1702_3440_1_2050 → @Eq.{1} Real ec1702_3440_1_1332 ec1702_3440_1_165 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4466 I A C n) (Nat.add ec1702_3440_1_2298 ec1702_3440_1_2050) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4470 I A C n ec1702_3440_1_165 ec1702_3440_1_1332 ec1702_3440_1_2298 ec1702_3440_1_2050 (ec1702_3440_1_5395 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5445 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_3038 I A C) (Nat.add ec1702_3440_1_1539 ec1702_3440_1_1573) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_5420 I A ec_h0 ec_h2 C n H h (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec1702_3440_1_3038 I A C) ec1702_3440_1_1462 Bool.false (nat_lit 15) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec1702_3440_1_3038 I A C) (ec1702_3440_1_1593 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec1702_3440_1_1495 I A C)) ec1702_3440_1_753 ec1702_3440_1_1022 (ec1702_3440_1_3044 I A C ec1702_3440_1_37 (ec1702_3440_1_1593 I A C) ec1702_3440_1_728 (ec1702_3440_1_3884 I A C)) (ec1702_3440_1_3044 I A C ec1702_3440_1_192 (ec1702_3440_1_1495 I A C) (ec1702_3440_1_2120 I A C) (ec1702_3440_1_3037 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.true (ec1702_3440_1_1420 I A C)).1))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5454 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4466 I A C n) (ec1702_3440_1_1871 I A C n) ec1702_3440_1_2726 → @Eq.{1} Real (ec1702_3440_1_1871 I A C n) (ec1702_3440_1_1730 I A C n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4466 I A C n) (Nat.add ec1702_3440_1_3475 ec1702_3440_1_2726) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4470 I A C n (ec1702_3440_1_1730 I A C n) (ec1702_3440_1_1871 I A C n) ec1702_3440_1_3475 ec1702_3440_1_2726 (ec1702_3440_1_5410 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5455 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @Eq.{1} Real (ec1702_3440_1_1964 I A C) (ec1702_3440_1_1526 I A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4556 I A C n) (Nat.add ec1702_3440_1_2669 ec1702_3440_1_2866) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5299 I A C n (ec1702_3440_1_4558 I A C n ec1702_3440_1_1824 (ec1702_3440_1_1526 I A C) (ec1702_3440_1_4533 I A C n) (ec1702_3440_1_4557 I A C n))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5458 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4556 I A C n) (Nat.add ec1702_3440_1_2669 ec1702_3440_1_2866) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5455 I A C n (ec1702_3440_1_3276 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5461 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4556 I A C n) (ec1702_3440_1_1964 I A C) ec1702_3440_1_2675 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4556 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec1702_3440_1_3612 I A C n) (ec1702_3440_1_1964 I A C)) (Nat.add ec1702_3440_1_2575 ec1702_3440_1_2675) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4568 I A C n (ec1702_3440_1_3612 I A C n) (ec1702_3440_1_1964 I A C) ec1702_3440_1_2575 ec1702_3440_1_2675 (ec1702_3440_1_5413 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5462 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4379 I A C n) (Nat.add ec1702_3440_1_3337 ec1702_3440_1_2506) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_5390 I A C n (ec1702_3440_1_4660 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5473 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4556 I A C n) (ec1702_3440_1_3581 I A C n) ec1702_3440_1_3536 → @Eq.{1} Real (ec1702_3440_1_3612 I A C n) (ec1702_3440_1_3581 I A C n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4556 I A C n) (Nat.add ec1702_3440_1_2577 ec1702_3440_1_3536) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4566 I A C n (ec1702_3440_1_3612 I A C n) (ec1702_3440_1_3581 I A C n) ec1702_3440_1_2577 ec1702_3440_1_3536 (ec1702_3440_1_5411 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5484 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4466 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec1702_3440_1_1342) (Nat.mul (nat_lit 1) ec1702_3440_1_2238) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4469 I A C n ec1702_3440_1_1342 ec1702_3440_1_2238 (nat_lit 1) (ec1702_3440_1_5448 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5485 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4466 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec1702_3440_1_1342)) (Nat.mul (nat_lit 594) ec1702_3440_1_2259) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4475 I A C n ec1702_3440_1_1342 ec1702_3440_1_2259 (nat_lit 594) (ec1702_3440_1_5447 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5486 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4466 I A C n) ec1702_3440_1_167 ec1702_3440_1_2345 → @Eq.{1} Real ec1702_3440_1_167 ec1702_3440_1_1342 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4466 I A C n) (Nat.add ec1702_3440_1_2259 ec1702_3440_1_2345) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4470 I A C n ec1702_3440_1_1342 ec1702_3440_1_167 ec1702_3440_1_2259 ec1702_3440_1_2345 (ec1702_3440_1_5447 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5490 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → @LE.le.{0} Real Real.instLE (ec1702_3440_1_1667 I A C) ec1702_3440_1_578 :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 42628) ec1702_3440_1_388 (ec1702_3440_1_2940 I A C) (Nat.add ec1702_3440_1_1539 ec1702_3440_1_1573) (ec1702_3440_1_1667 I A C) ec1702_3440_1_578 (Nat.mul (nat_lit 16) ec1702_3440_1_818) ec1702_3440_1_697 (ec1702_3440_1_3058 I A C (ec1702_3440_1_1593 I A C) ec1702_3440_1_818 (nat_lit 16) (ec1702_3440_1_3040 I A C ec1702_3440_1_37 (ec1702_3440_1_1593 I A C) ec1702_3440_1_728 (ec1702_3440_1_3884 I A C))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec1702_3440_1_3038 I A C) ec1702_3440_1_447 ec1702_3440_1_697 (ec1702_3440_1_3058 I A C ec1702_3440_1_306 ec1702_3440_1_620 (nat_lit 10625) (ec1702_3440_1_3040 I A C (nat_lit 1) ec1702_3440_1_306 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 42628)) (ec1702_3440_1_4109 I A C)))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (ec1702_3440_1_5445 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5501 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4379 I A C n) (Nat.mul (Nat.succ (nat_lit 63)) ec1702_3440_1_3666) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_4387 I A C n ec1702_3440_1_3666 Bool.false (nat_lit 63) (ec1702_3440_1_5462 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5504 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4556 I A C n) (Nat.mul (Nat.succ (nat_lit 18446744073709551615)) ec1702_3440_1_3511) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4562 I A C n ec1702_3440_1_3511 Bool.false (nat_lit 18446744073709551615) (ec1702_3440_1_5458 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5505 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @LE.le.{0} Real Real.instLE (ec1702_3440_1_1296 n) (ec1702_3440_1_502 I A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4466 I A C n) (Nat.add ec1702_3440_1_2516 ec1702_3440_1_2798) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5267 I A C n (ec1702_3440_1_4735 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5507 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @LE.le.{0} Real Real.instLE ec1702_3440_1_1332 (ec1702_3440_1_60 n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4379 I A C n) (Nat.add ec1702_3440_1_1875 ec1702_3440_1_2312) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5150 I A C n (ec1702_3440_1_4775 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5510 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4466 I A C n) ec1702_3440_1_291 ec1702_3440_1_2484 → @LE.le.{0} Real Real.instLE ec1702_3440_1_1395 ec1702_3440_1_291 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4466 I A C n) (Nat.add ec1702_3440_1_2314 ec1702_3440_1_2484) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4468 I A C n ec1702_3440_1_1395 ec1702_3440_1_291 ec1702_3440_1_2314 ec1702_3440_1_2484 (ec1702_3440_1_5485 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5514 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @Eq.{1} Real (ec1702_3440_1_1851 I A C n) (ec1702_3440_1_1871 I A C n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4466 I A C n) (Nat.add ec1702_3440_1_2709 ec1702_3440_1_2628) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4924 I A C n (ec1702_3440_1_5043 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5516 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4379 I A C n) ec1702_3440_1_3671 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4379 I A C n) (Nat.add ec1702_3440_1_3678 ec1702_3440_1_3671) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_4382 I A C n ec1702_3440_1_3678 ec1702_3440_1_3671 Bool.false Bool.false (ec1702_3440_1_5501 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5524 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4556 I A C n) (ec1702_3440_1_2596 I A C n) ec1702_3440_1_2753 → @Eq.{1} Real (ec1702_3440_1_2849 I A C n) (ec1702_3440_1_2596 I A C n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4556 I A C n) (Nat.add ec1702_3440_1_2487 ec1702_3440_1_2753) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4566 I A C n (ec1702_3440_1_2849 I A C n) (ec1702_3440_1_2596 I A C n) ec1702_3440_1_2487 ec1702_3440_1_2753 (ec1702_3440_1_5481 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5528 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4466 I A C n) ec1702_3440_1_1401 ec1702_3440_1_2299 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4466 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec1702_3440_1_3624 I A C n) ec1702_3440_1_1401) (Nat.add ec1702_3440_1_2201 ec1702_3440_1_2299) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4474 I A C n (ec1702_3440_1_3624 I A C n) ec1702_3440_1_1401 ec1702_3440_1_2201 ec1702_3440_1_2299 (ec1702_3440_1_5500 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5529 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @Eq.{1} Real (ec1702_3440_1_1697 n) (ec1702_3440_1_183 n (ec1702_3440_1_1373 n)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4379 I A C n) (Nat.add ec1702_3440_1_2611 ec1702_3440_1_3211) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4388 I A C n (ec1702_3440_1_1697 n) (ec1702_3440_1_183 n (ec1702_3440_1_1373 n)) ec1702_3440_1_2611 ec1702_3440_1_3211 (ec1702_3440_1_4376 I A C n ec1702_3440_1_1548 (ec1702_3440_1_1697 n) (ec1702_3440_1_4128 I A C n) (ec1702_3440_1_4683 I A C n)) (ec1702_3440_1_5363 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5530 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45952334281423979616760978472960) ec1702_3440_1_1882 (ec1702_3440_1_4555 I A C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec1702_3440_1_2002 I A C n))) (Nat.mul (nat_lit 2) ec1702_3440_1_2834) → ∀ (n_1 : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 45952334281423979616760978472960) ec1702_3440_1_1882 (Nat.add (Nat.add ec1702_3440_1_4481 ec1702_3440_1_4497) (Nat.mul (Nat.succ n_1) (Nat.add (Nat.mul (nat_lit 2) ec1702_3440_1_2834) ec1702_3440_1_2575)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45952334281423979616760978472960) ec1702_3440_1_1882 (ec1702_3440_1_4555 I A C n)) (Nat.add ec1702_3440_1_4481 ec1702_3440_1_4497) s → @LE.le.{0} Real Real.instLE (ec1702_3440_1_3612 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec1702_3440_1_2002 I A C n)) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 45952334281423979616760978472960) ec1702_3440_1_1882 (ec1702_3440_1_4555 I A C n) (Nat.add ec1702_3440_1_4481 ec1702_3440_1_4497) (ec1702_3440_1_3612 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec1702_3440_1_2002 I A C n)) ec1702_3440_1_2575 (Nat.mul (nat_lit 2) ec1702_3440_1_2834) (ec1702_3440_1_5413 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5531 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_3217 I A C) (Nat.add ec1702_3440_1_1196 ec1702_3440_1_958) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_3227 I A C (ec1702_3440_1_1667 I A C) ec1702_3440_1_578 ec1702_3440_1_1196 ec1702_3440_1_958 (ec1702_3440_1_3230 I A C (ec1702_3440_1_1593 I A C) ec1702_3440_1_1067 (nat_lit 16) (ec1702_3440_1_3212 I A C ec1702_3440_1_254 (ec1702_3440_1_1593 I A C) ec1702_3440_1_1418 (ec1702_3440_1_3954 I A C))) (ec1702_3440_1_3230 I A C ec1702_3440_1_306 ec1702_3440_1_707 (nat_lit 10625) (ec1702_3440_1_3212 I A C (nat_lit 1) ec1702_3440_1_306 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 46724)) (ec1702_3440_1_4296 I A C))) (ec1702_3440_1_5490 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5532 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4466 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec1702_3440_1_2074 I A C n) ec1702_3440_1_1401) ec1702_3440_1_3393 → @LE.le.{0} Real Real.instLE (ec1702_3440_1_3624 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec1702_3440_1_2074 I A C n) ec1702_3440_1_1401) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4466 I A C n) (Nat.add ec1702_3440_1_2142 ec1702_3440_1_3393) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4468 I A C n (ec1702_3440_1_3624 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec1702_3440_1_2074 I A C n) ec1702_3440_1_1401) ec1702_3440_1_2142 ec1702_3440_1_3393 (ec1702_3440_1_5497 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5537 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_3217 I A C) ec1702_3440_1_1707 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_3217 I A C) (Nat.add ec1702_3440_1_1696 ec1702_3440_1_1707) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_3225 I A C ec1702_3440_1_1696 ec1702_3440_1_1707 Bool.false Bool.false (ec1702_3440_1_5531 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5545 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4466 I A C n) (Nat.add ec1702_3440_1_2516 ec1702_3440_1_2798) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_5505 I A C n (ec1702_3440_1_4515 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5547 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4466 I A C n) (Nat.add ec1702_3440_1_2709 ec1702_3440_1_2628) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5514 I A C n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.true (ec1702_3440_1_1822 I A C n) (ec1702_3440_1_1799 I A C n) (ec1702_3440_1_4408 I A C n))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5548 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4379 I A C n) (Nat.add ec1702_3440_1_1875 ec1702_3440_1_2312) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_5507 I A C n (ec1702_3440_1_4499 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5555 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4379 I A C n) (Nat.add ec1702_3440_1_2662 ec1702_3440_1_3269) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_5403 I A C n ((ec1702_3440_1_2761 I A C n).2.2.2.2.2.2.2.2.2.2.1 ((ec1702_3440_1_2761 I A C n).1 (ec1702_3440_1_4517 I A ec_h0 ec_h2 C n H h) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec1702_3440_1_1598 n) (ec1702_3440_1_2008 n) (ec1702_3440_1_4654 I A ec_h0 ec_h2 C n H h) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec1702_3440_1_2008 n) (ec1702_3440_1_1598 n) (ec1702_3440_1_4477 n)))))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5559 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4556 I A C n) ec1702_3440_1_3826 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4556 I A C n) (Nat.add ec1702_3440_1_3532 ec1702_3440_1_3826) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4567 I A C n ec1702_3440_1_3532 ec1702_3440_1_3826 Bool.false Bool.false (ec1702_3440_1_5504 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5564 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4379 I A C n) (Nat.mul (Nat.succ (nat_lit 255)) ec1702_3440_1_3061) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_4387 I A C n ec1702_3440_1_3061 Bool.false (nat_lit 255) (ec1702_3440_1_5548 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5572 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4466 I A C n) (Nat.mul (Nat.succ (nat_lit 255)) ec1702_3440_1_3435) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_4472 I A C n ec1702_3440_1_3435 Bool.false (nat_lit 255) (ec1702_3440_1_5545 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5573 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4466 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec1702_3440_1_3624 I A C n) ec1702_3440_1_1401) ec1702_3440_1_3195 → @LE.le.{0} Real Real.instLE (ec1702_3440_1_3787 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec1702_3440_1_3624 I A C n) ec1702_3440_1_1401) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4466 I A C n) (Nat.add ec1702_3440_1_2101 ec1702_3440_1_3195) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4468 I A C n (ec1702_3440_1_3787 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec1702_3440_1_3624 I A C n) ec1702_3440_1_1401) ec1702_3440_1_2101 ec1702_3440_1_3195 (ec1702_3440_1_5525 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5574 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_3217 I A C) (Nat.add ec1702_3440_1_1696 ec1702_3440_1_1707) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_5537 I A ec_h0 ec_h2 C n H h (ec1702_3440_1_3222 I A C ec1702_3440_1_1617 Bool.false (nat_lit 1023) (ec1702_3440_1_3227 I A C ec1702_3440_1_1342 ec1702_3440_1_306 ec1702_3440_1_1198 ec1702_3440_1_831 (ec1702_3440_1_3212 I A C ec1702_3440_1_352 ec1702_3440_1_1342 (ec1702_3440_1_2587 I A C) (ec1702_3440_1_3213 I A C)) (ec1702_3440_1_4366 I A C) ec1702_3440_1_2585))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5575 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4466 I A C n) (Nat.mul (Nat.succ (nat_lit 127)) ec1702_3440_1_3440) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4472 I A C n ec1702_3440_1_3440 Bool.false (nat_lit 127) (ec1702_3440_1_5547 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5577 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4379 I A C n) (Nat.mul (Nat.succ (nat_lit 63)) ec1702_3440_1_3655) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_4387 I A C n ec1702_3440_1_3655 Bool.false (nat_lit 63) (ec1702_3440_1_5555 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5581 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_3217 I A C) ec1702_3440_1_1795 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_3217 I A C) (Nat.add ec1702_3440_1_2692 ec1702_3440_1_1795) (Bool.or Bool.false Bool.true) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_3225 I A C ec1702_3440_1_2692 ec1702_3440_1_1795 Bool.false Bool.true (ec1702_3440_1_5574 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5584 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4556 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec1702_3440_1_2708 I A C n))) (Nat.mul (nat_lit 10) ec1702_3440_1_2423) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4565 I A C n (ec1702_3440_1_2708 I A C n) ec1702_3440_1_2423 (nat_lit 10) (ec1702_3440_1_5538 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5590 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4556 I A C n) (ec1702_3440_1_2849 I A C n) ec1702_3440_1_2494 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4556 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec1702_3440_1_2708 I A C n) (ec1702_3440_1_2849 I A C n)) (Nat.add ec1702_3440_1_2379 ec1702_3440_1_2494) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4568 I A C n (ec1702_3440_1_2708 I A C n) (ec1702_3440_1_2849 I A C n) ec1702_3440_1_2379 ec1702_3440_1_2494 (ec1702_3440_1_5539 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5599 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4379 I A C n) ec1702_3440_1_3638 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4379 I A C n) (Nat.add ec1702_3440_1_3085 ec1702_3440_1_3638) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_4382 I A C n ec1702_3440_1_3085 ec1702_3440_1_3638 Bool.false Bool.false (ec1702_3440_1_5564 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5600 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4466 I A C n) (ec1702_3440_1_60 n) ec1702_3440_1_2566 → @LE.le.{0} Real Real.instLE ec1702_3440_1_1332 (ec1702_3440_1_60 n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4466 I A C n) (Nat.add ec1702_3440_1_2040 ec1702_3440_1_2566) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4468 I A C n ec1702_3440_1_1332 (ec1702_3440_1_60 n) ec1702_3440_1_2040 ec1702_3440_1_2566 (ec1702_3440_1_5560 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5608 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4379 I A C n) (Nat.add ec1702_3440_1_2611 ec1702_3440_1_3211) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_5529 I A C n ((ec1702_3440_1_1424 n).2.2.2.2.2.2.2.2.2.2.1 (ec1702_3440_1_4654 I A ec_h0 ec_h2 C n H h))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5613 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @LE.le.{0} Real Real.instLE ec1702_3440_1_1395 ec1702_3440_1_291 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4379 I A C n) (Nat.add ec1702_3440_1_1976 ec1702_3440_1_2193) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5151 I A C n (ec1702_3440_1_4973 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5614 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4219 I A C n) (Nat.add ec1702_3440_1_3007 ec1702_3440_1_3224) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_5225 I A ec_h0 ec_h2 C n H h (ec1702_3440_1_4889 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5615 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4379 I A C n) (Nat.add ec1702_3440_1_1976 ec1702_3440_1_2193) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5613 I A C n ec1702_3440_1_899

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5619 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4466 I A C n) ec1702_3440_1_3918 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4466 I A C n) (Nat.add ec1702_3440_1_3468 ec1702_3440_1_3918) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4471 I A C n ec1702_3440_1_3468 ec1702_3440_1_3918 Bool.false Bool.false (ec1702_3440_1_5575 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5621 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4466 I A C n) ec1702_3440_1_4112 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4466 I A C n) (Nat.add ec1702_3440_1_3465 ec1702_3440_1_4112) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_4471 I A C n ec1702_3440_1_3465 ec1702_3440_1_4112 Bool.false Bool.false (ec1702_3440_1_5572 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5624 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4379 I A C n) (Nat.mul (Nat.succ (nat_lit 63)) ec1702_3440_1_3629) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_4387 I A C n ec1702_3440_1_3629 Bool.false (nat_lit 63) (ec1702_3440_1_5608 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5625 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4466 I A C n) ec1702_3440_1_1342 ec1702_3440_1_2238 → @Eq.{1} Real ec1702_3440_1_1342 ec1702_3440_1_306 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4466 I A C n) (Nat.add ec1702_3440_1_1985 ec1702_3440_1_2238) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4470 I A C n ec1702_3440_1_306 ec1702_3440_1_1342 ec1702_3440_1_1985 ec1702_3440_1_2238 (ec1702_3440_1_5596 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5634 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4556 I A C n) (ec1702_3440_1_2849 I A C n) ec1702_3440_1_2494 → @LE.le.{0} Real Real.instLE (ec1702_3440_1_2773 I A C n) (ec1702_3440_1_2849 I A C n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4556 I A C n) (Nat.add ec1702_3440_1_2491 ec1702_3440_1_2494) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4561 I A C n (ec1702_3440_1_2773 I A C n) (ec1702_3440_1_2849 I A C n) ec1702_3440_1_2491 ec1702_3440_1_2494 (ec1702_3440_1_5584 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5635 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4219 I A C n) ec1702_3440_1_4007 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4219 I A C n) (Nat.add ec1702_3440_1_3718 ec1702_3440_1_4007) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_4240 I A C n ec1702_3440_1_3718 ec1702_3440_1_4007 Bool.false Bool.false (ec1702_3440_1_5614 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5647 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_3217 I A C) (Nat.add ec1702_3440_1_2692 ec1702_3440_1_1795) (Bool.or Bool.false Bool.true) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_5581 I A ec_h0 ec_h2 C n H h (ec1702_3440_1_3225 I A C ec1702_3440_1_1235 ec1702_3440_1_1154 Bool.false Bool.true (ec1702_3440_1_3222 I A C ec1702_3440_1_1081 Bool.false (nat_lit 15) (ec1702_3440_1_3227 I A C OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec1702_3440_1_493 (nat_lit 0) ec1702_3440_1_964 (ec1702_3440_1_3220 I A C) (ec1702_3440_1_3216 I A C ec1702_3440_1_9 ec1702_3440_1_493 ec1702_3440_1_778 (ec1702_3440_1_4182 I A C)) ec1702_3440_1_894)) (ec1702_3440_1_3222 I A C ec1702_3440_1_1006 Bool.true (nat_lit 9600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec1702_3440_1_3217 I A C) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec1702_3440_1_306 (nat_lit 0) ec1702_3440_1_831 (ec1702_3440_1_3220 I A C) (ec1702_3440_1_4366 I A C) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5649 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4556 I A C n) (ec1702_3440_1_1397 I A C n) ec1702_3440_1_3250 → @Eq.{1} Real (ec1702_3440_1_1582 I A C n) (ec1702_3440_1_1397 I A C n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4556 I A C n) (Nat.add ec1702_3440_1_2352 ec1702_3440_1_3250) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4566 I A C n (ec1702_3440_1_1582 I A C n) (ec1702_3440_1_1397 I A C n) ec1702_3440_1_2352 ec1702_3440_1_3250 (ec1702_3440_1_5603 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5650 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @Eq.{1} Real (ec1702_3440_1_292 n) (ec1702_3440_1_176 n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4466 I A C n) (Nat.add ec1702_3440_1_2566 ec1702_3440_1_2680) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5246 I A C n (ec1702_3440_1_4953 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5651 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4466 I A C n) (Nat.add ec1702_3440_1_2566 ec1702_3440_1_2680) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5650 I A C n (ec1702_3440_1_163 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5658 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec1702_3440_1_306 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4466 I A C n) (Nat.add (nat_lit 0) ec1702_3440_1_1973) Bool.true :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4467 I A C n OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec1702_3440_1_306 (nat_lit 0) ec1702_3440_1_1973 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec1702_3440_1_4466 I A C n)) (ec1702_3440_1_5597 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5659 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4466 I A C n) (Nat.add (nat_lit 0) ec1702_3440_1_1973) Bool.true :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5658 I A C n OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5661 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4466 I A C n) (ec1702_3440_1_183 n ec1702_3440_1_1401) ec1702_3440_1_3297 → @LE.le.{0} Real Real.instLE (ec1702_3440_1_1147 n) (ec1702_3440_1_183 n ec1702_3440_1_1401) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4466 I A C n) (Nat.add ec1702_3440_1_1944 ec1702_3440_1_3297) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4468 I A C n (ec1702_3440_1_1147 n) (ec1702_3440_1_183 n ec1702_3440_1_1401) ec1702_3440_1_1944 ec1702_3440_1_3297 (ec1702_3440_1_5623 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5665 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4466 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec1702_3440_1_2074 I A C n) ec1702_3440_1_1401) (Nat.add ec1702_3440_1_2831 ec1702_3440_1_2299) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4474 I A C n (ec1702_3440_1_2074 I A C n) ec1702_3440_1_1401 ec1702_3440_1_2831 ec1702_3440_1_2299 (ec1702_3440_1_4464 I A C n ec1702_3440_1_1725 (ec1702_3440_1_2074 I A C n) (ec1702_3440_1_4424 I A C n) (ec1702_3440_1_4674 I A C n)) (ec1702_3440_1_5484 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5667 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec1702_3440_1_3612 I A C n))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec1702_3440_1_2002 I A C n))) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) (ec1702_3440_1_3612 I A C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 1) (ec1702_3440_1_2002 I A C n)) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_300 (ec1702_3440_1_3612 I A C n) (ec1702_3440_1_2002 I A C n) (ec1702_3440_1_5666 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5674 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4466 I A C n) (Nat.mul (Nat.succ (nat_lit 127)) ec1702_3440_1_3396) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4472 I A C n ec1702_3440_1_3396 Bool.false (nat_lit 127) (ec1702_3440_1_5651 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5683 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4466 I A C n) (Nat.mul (Nat.succ (nat_lit 7137)) ec1702_3440_1_2075) Bool.true :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4472 I A C n ec1702_3440_1_2075 Bool.true (nat_lit 7137) (ec1702_3440_1_5659 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5688 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4219 I A C n) (Nat.add ec1702_3440_1_3615 ec1702_3440_1_3592) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_5120 I A ec_h0 ec_h2 C n H h (ec1702_3440_1_5167 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5691 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → @LT.lt.{0} Real Real.instLT (ec1702_3440_1_2362 I A C) ec1702_3440_1_493 :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 46724) ec1702_3440_1_564 (ec1702_3440_1_3076 I A C) (Nat.add ec1702_3440_1_2692 ec1702_3440_1_1795) (ec1702_3440_1_2362 I A C) ec1702_3440_1_493 (Nat.add ec1702_3440_1_1117 ec1702_3440_1_1259) (ec1702_3440_1_642 ec1702_3440_1_9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec1702_3440_1_3217 I A C) (ec1702_3440_1_1593 I A C) ec1702_3440_1_1364 ec1702_3440_1_1117 ec1702_3440_1_1259 (ec1702_3440_1_3216 I A C ec1702_3440_1_254 (ec1702_3440_1_1593 I A C) ec1702_3440_1_1418 (ec1702_3440_1_3954 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec1702_3440_1_3217 I A C) ec1702_3440_1_1342 ec1702_3440_1_1193 (nat_lit 64) (ec1702_3440_1_3216 I A C ec1702_3440_1_352 ec1702_3440_1_1342 (ec1702_3440_1_2587 I A C) (ec1702_3440_1_3213 I A C)))) (ec1702_3440_1_3212 I A C ec1702_3440_1_9 ec1702_3440_1_493 ec1702_3440_1_778 (ec1702_3440_1_4182 I A C)) (nat_lit 15) (@Eq.refl.{1} Bool Bool.true) (ec1702_3440_1_5647 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5693 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → ec1702_3440_1_360 (ec1702_3440_1_1612 I A C) → False :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (ec1702_3440_1_360 (ec1702_3440_1_1612 I A C)) ec1702_3440_1_493 (ec1702_3440_1_2362 I A C) (ec1702_3440_1_301 ec1702_3440_1_306 (ec1702_3440_1_1526 I A C) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule) (ec1702_3440_1_5691 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5694 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → @LT.lt.{0} Real Real.instLT (ec1702_3440_1_1612 I A C) ec1702_3440_1_306 :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_349 (ec1702_3440_1_1612 I A C) (ec1702_3440_1_5693 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5699 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4556 I A C n) (ec1702_3440_1_3520 I A C n) ec1702_3440_1_3313 → @Eq.{1} Real (ec1702_3440_1_3304 I A C n) (ec1702_3440_1_3520 I A C n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4556 I A C n) (Nat.add ec1702_3440_1_2288 ec1702_3440_1_3313) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4566 I A C n (ec1702_3440_1_3304 I A C n) (ec1702_3440_1_3520 I A C n) ec1702_3440_1_2288 ec1702_3440_1_3313 (ec1702_3440_1_5655 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5706 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4466 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec1702_3440_1_502 I A C) ec1702_3440_1_1401) (Nat.add ec1702_3440_1_2798 ec1702_3440_1_2299) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4474 I A C n (ec1702_3440_1_502 I A C) ec1702_3440_1_1401 ec1702_3440_1_2798 ec1702_3440_1_2299 (ec1702_3440_1_4735 I A C n) (ec1702_3440_1_5484 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5707 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4466 I A C n) ec1702_3440_1_3541 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4466 I A C n) (Nat.add ec1702_3440_1_3420 ec1702_3440_1_3541) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4471 I A C n ec1702_3440_1_3420 ec1702_3440_1_3541 Bool.false Bool.false (ec1702_3440_1_5674 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5723 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_3192 I A C) (Nat.add ec1702_3440_1_1124 ec1702_3440_1_536) Bool.true :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec1702_3440_1_3192 I A C) (ec1702_3440_1_1612 I A C) ec1702_3440_1_306 ec1702_3440_1_1124 ec1702_3440_1_536 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec1702_3440_1_3192 I A C) (ec1702_3440_1_1526 I A C) ec1702_3440_1_1016 (nat_lit 18446744073709551616) (ec1702_3440_1_3183 I A C ec1702_3440_1_250 (ec1702_3440_1_1526 I A C) (ec1702_3440_1_2443 I A C) (ec1702_3440_1_3194 I A C))) (ec1702_3440_1_3186 I A C (nat_lit 1) ec1702_3440_1_306 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 147573952589676412932)) (ec1702_3440_1_4157 I A C)) (ec1702_3440_1_5694 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5726 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_3192 I A C) ec1702_3440_1_1586 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_3192 I A C) (Nat.add ec1702_3440_1_1481 ec1702_3440_1_1586) (Bool.or Bool.true Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec1702_3440_1_3192 I A C) ec1702_3440_1_1481 ec1702_3440_1_1586 Bool.true Bool.false (ec1702_3440_1_5723 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5732 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4466 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec1702_3440_1_1354 I A C) (ec1702_3440_1_1147 n)) (Nat.add ec1702_3440_1_2881 ec1702_3440_1_1947) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4474 I A C n (ec1702_3440_1_1354 I A C) (ec1702_3440_1_1147 n) ec1702_3440_1_2881 ec1702_3440_1_1947 (ec1702_3440_1_4464 I A C n ec1702_3440_1_1788 (ec1702_3440_1_1354 I A C) (ec1702_3440_1_4439 I A C n) (ec1702_3440_1_4462 I A C n)) (ec1702_3440_1_5622 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5736 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4556 I A C n) (ec1702_3440_1_1822 I A C n) ec1702_3440_1_2126 → @Eq.{1} Real (ec1702_3440_1_1822 I A C n) (ec1702_3440_1_1799 I A C n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4556 I A C n) (Nat.add ec1702_3440_1_2233 ec1702_3440_1_2126) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4564 I A C n (ec1702_3440_1_1799 I A C n) (ec1702_3440_1_1822 I A C n) ec1702_3440_1_2233 ec1702_3440_1_2126 (ec1702_3440_1_5696 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5743 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @Eq.{1} Real (ec1702_3440_1_1871 I A C n) (ec1702_3440_1_1730 I A C n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4466 I A C n) (Nat.add ec1702_3440_1_3475 ec1702_3440_1_2726) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5454 I A C n (ec1702_3440_1_4844 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5746 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_3192 I A C) (Nat.add ec1702_3440_1_1481 ec1702_3440_1_1586) (Bool.or Bool.true Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_5726 I A ec_h0 ec_h2 C n H h (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec1702_3440_1_3192 I A C) ec1702_3440_1_1464 Bool.false (nat_lit 18446744073709551615) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec1702_3440_1_3192 I A C) (ec1702_3440_1_1964 I A C) (ec1702_3440_1_1526 I A C) ec1702_3440_1_708 ec1702_3440_1_968 (ec1702_3440_1_3183 I A C ec1702_3440_1_85 (ec1702_3440_1_1964 I A C) ec1702_3440_1_844 (ec1702_3440_1_3948 I A C)) (ec1702_3440_1_3186 I A C ec1702_3440_1_250 (ec1702_3440_1_1526 I A C) (ec1702_3440_1_2443 I A C) (ec1702_3440_1_3194 I A C)) (ec1702_3440_1_3276 I A C)))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5758 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (n_1 : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 45952334281423979616760978472960) ec1702_3440_1_1882 (Nat.add (Nat.add ec1702_3440_1_4481 ec1702_3440_1_4497) (Nat.mul (Nat.succ n_1) (Nat.add (Nat.mul (nat_lit 2) ec1702_3440_1_2834) ec1702_3440_1_2575)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45952334281423979616760978472960) ec1702_3440_1_1882 (ec1702_3440_1_4555 I A C n)) (Nat.add ec1702_3440_1_4481 ec1702_3440_1_4497) s → @LE.le.{0} Real Real.instLE (ec1702_3440_1_3612 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec1702_3440_1_2002 I A C n)) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5530 I A C n (ec1702_3440_1_4565 I A C n (ec1702_3440_1_2002 I A C n) ec1702_3440_1_2834 (nat_lit 2) (ec1702_3440_1_4559 I A C n ec1702_3440_1_1734 (ec1702_3440_1_2002 I A C n) (ec1702_3440_1_4525 I A C n) (ec1702_3440_1_4701 I A C n)))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5759 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 45952334281423979616760978472960) ec1702_3440_1_1882 (Nat.add (Nat.add ec1702_3440_1_4481 ec1702_3440_1_4497) (Nat.mul (Nat.succ (nat_lit 18446744073709551615)) (Nat.add (Nat.mul (nat_lit 2) ec1702_3440_1_2834) ec1702_3440_1_2575)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45952334281423979616760978472960) ec1702_3440_1_1882 (ec1702_3440_1_4555 I A C n)) (Nat.add ec1702_3440_1_4481 ec1702_3440_1_4497) s → @LE.le.{0} Real Real.instLE (ec1702_3440_1_3612 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec1702_3440_1_2002 I A C n)) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5758 I A C n (nat_lit 18446744073709551615)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5760 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45952334281423979616760978472960) ec1702_3440_1_1882 (ec1702_3440_1_4555 I A C n)) (Nat.add ec1702_3440_1_4481 ec1702_3440_1_4497) s → @LE.le.{0} Real Real.instLE (ec1702_3440_1_3612 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec1702_3440_1_2002 I A C n)) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5759 I A C n (@Eq.refl.{1} Bool Bool.true)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5761 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45952334281423979616760978472960) ec1702_3440_1_1882 (ec1702_3440_1_4555 I A C n)) (Nat.add ec1702_3440_1_4481 ec1702_3440_1_4497) Bool.true → @LE.le.{0} Real Real.instLE (ec1702_3440_1_3612 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec1702_3440_1_2002 I A C n)) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5760 I A C n Bool.true

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5762 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @Eq.{1} Real (ec1702_3440_1_1296 n) (ec1702_3440_1_271 n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4466 I A C n) (Nat.add ec1702_3440_1_2638 ec1702_3440_1_2513) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5247 I A C n (ec1702_3440_1_5213 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5763 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4466 I A C n) (Nat.add ec1702_3440_1_2638 ec1702_3440_1_2513) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5762 I A C n (ec1702_3440_1_897 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5777 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → @LT.lt.{0} Real Real.instLT (ec1702_3440_1_2030 I A C) ec1702_3440_1_306 :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 147573952589676412932) ec1702_3440_1_344 (ec1702_3440_1_3077 I A C) (Nat.add ec1702_3440_1_1481 ec1702_3440_1_1586) (ec1702_3440_1_2030 I A C) ec1702_3440_1_306 (Nat.mul (nat_lit 18446744073709551616) ec1702_3440_1_815) (ec1702_3440_1_497 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec1702_3440_1_3192 I A C) (ec1702_3440_1_1964 I A C) ec1702_3440_1_815 (nat_lit 18446744073709551616) (ec1702_3440_1_3186 I A C ec1702_3440_1_85 (ec1702_3440_1_1964 I A C) ec1702_3440_1_844 (ec1702_3440_1_3948 I A C))) (ec1702_3440_1_3183 I A C (nat_lit 1) ec1702_3440_1_306 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 147573952589676412932)) (ec1702_3440_1_4157 I A C)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec1702_3440_1_5746 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5781 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4556 I A C n) (ec1702_3440_1_3763 I A C n) ec1702_3440_1_3392 → @Eq.{1} Real (ec1702_3440_1_3779 I A C n) (ec1702_3440_1_3763 I A C n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4556 I A C n) (Nat.add ec1702_3440_1_2139 ec1702_3440_1_3392) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4566 I A C n (ec1702_3440_1_3779 I A C n) (ec1702_3440_1_3763 I A C n) ec1702_3440_1_2139 ec1702_3440_1_3392 (ec1702_3440_1_5740 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5788 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4466 I A C n) (Nat.mul (Nat.succ (nat_lit 255)) ec1702_3440_1_3363) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4472 I A C n ec1702_3440_1_3363 Bool.false (nat_lit 255) (ec1702_3440_1_5763 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5789 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4466 I A C n) (Nat.add ec1702_3440_1_3475 ec1702_3440_1_2726) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_5743 I A C n (ec1702_3440_1_4660 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5796 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @LE.le.{0} Real Real.instLE (ec1702_3440_1_1354 I A C) (ec1702_3440_1_1743 I A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4466 I A C n) (Nat.add ec1702_3440_1_2870 ec1702_3440_1_3370) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4468 I A C n (ec1702_3440_1_1354 I A C) (ec1702_3440_1_1743 I A C) ec1702_3440_1_2870 ec1702_3440_1_3370 (ec1702_3440_1_4463 I A C n ec1702_3440_1_1788 (ec1702_3440_1_1354 I A C) (ec1702_3440_1_4439 I A C n) (ec1702_3440_1_4462 I A C n)) (ec1702_3440_1_5706 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5797 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_2847 I A C n) (Nat.add ec1702_3440_1_1714 ec1702_3440_1_3043) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_5334 I A ec_h0 ec_h2 C n H h (ec1702_3440_1_5210 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5806 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4556 I A C n) (ec1702_3440_1_3779 I A C n) ec1702_3440_1_2151 → @LT.lt.{0} Real Real.instLT (ec1702_3440_1_1822 I A C n) (ec1702_3440_1_3779 I A C n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4556 I A C n) (Nat.add ec1702_3440_1_2109 ec1702_3440_1_2151) Bool.true :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4563 I A C n (ec1702_3440_1_1822 I A C n) (ec1702_3440_1_3779 I A C n) ec1702_3440_1_2109 ec1702_3440_1_2151 (ec1702_3440_1_5774 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5812 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4466 I A C n) (Nat.mul (Nat.succ (nat_lit 127)) ec1702_3440_1_3748) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_4472 I A C n ec1702_3440_1_3748 Bool.false (nat_lit 127) (ec1702_3440_1_5789 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5817 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → @LE.le.{0} Real Real.instLE ec1702_3440_1_419 (ec1702_3440_1_1280 I A C n) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 1295104) ec1702_3440_1_550 (ec1702_3440_1_2605 I A C n) (Nat.add ec1702_3440_1_1714 ec1702_3440_1_3043) ec1702_3440_1_419 (ec1702_3440_1_1280 I A C n) (Nat.mul (nat_lit 4675) ec1702_3440_1_734) (Nat.mul (nat_lit 128) ec1702_3440_1_1109) (ec1702_3440_1_2869 I A C n ec1702_3440_1_306 ec1702_3440_1_734 (nat_lit 4675) (ec1702_3440_1_2856 I A C n (nat_lit 1) ec1702_3440_1_306 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1295104)) (ec1702_3440_1_4134 I A C n))) (ec1702_3440_1_2868 I A C n (ec1702_3440_1_1165 I A C n) ec1702_3440_1_1109 (nat_lit 128) (ec1702_3440_1_2852 I A C n ec1702_3440_1_242 (ec1702_3440_1_1165 I A C n) (ec1702_3440_1_1483 I A C) (ec1702_3440_1_3770 I A C n))) (nat_lit 63) (@Eq.refl.{1} Bool Bool.true) Bool.false (ec1702_3440_1_5797 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5818 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @LT.lt.{0} Real Real.instLT (ec1702_3440_1_1108 I A C n) (ec1702_3440_1_2378 I A C n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4556 I A C n) (Nat.add ec1702_3440_1_2640 ec1702_3440_1_2744) Bool.true :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5387 I A C n (ec1702_3440_1_5186 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5821 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_3846 I A C n) (Nat.add ec1702_3440_1_1134 ec1702_3440_1_552) Bool.true :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_3848 I A C n (ec1702_3440_1_2030 I A C) ec1702_3440_1_306 ec1702_3440_1_1134 ec1702_3440_1_552 (ec1702_3440_1_3851 I A C n (ec1702_3440_1_1964 I A C) ec1702_3440_1_1021 (nat_lit 18446744073709551616) (ec1702_3440_1_3844 I A C n ec1702_3440_1_264 (ec1702_3440_1_1964 I A C) (ec1702_3440_1_3677 I A C n) (ec1702_3440_1_3847 I A C n))) (ec1702_3440_1_4528 I A C n) (ec1702_3440_1_5777 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5827 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4556 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 11) (ec1702_3440_1_331 I A C))) (Nat.mul (nat_lit 11) ec1702_3440_1_2053) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4565 I A C n (ec1702_3440_1_331 I A C) ec1702_3440_1_2053 (nat_lit 11) (ec1702_3440_1_5803 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5831 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_3846 I A C n) ec1702_3440_1_2007 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_3846 I A C n) (Nat.add ec1702_3440_1_1447 ec1702_3440_1_2007) (Bool.or Bool.true Bool.true) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_3852 I A C n ec1702_3440_1_1447 ec1702_3440_1_2007 Bool.true Bool.true (ec1702_3440_1_5821 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5835 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @Eq.{1} Real (ec1702_3440_1_2849 I A C n) (ec1702_3440_1_2596 I A C n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4556 I A C n) (Nat.add ec1702_3440_1_2487 ec1702_3440_1_2753) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5524 I A C n (ec1702_3440_1_4958 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5848 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_2693 I A C n) (Nat.add ec1702_3440_1_737 ec1702_3440_1_1085) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec1702_3440_1_2693 I A C n) ec1702_3440_1_419 (ec1702_3440_1_1280 I A C n) ec1702_3440_1_737 ec1702_3440_1_1085 (ec1702_3440_1_2725 I A C n ec1702_3440_1_306 ec1702_3440_1_608 (nat_lit 4675) (ec1702_3440_1_2696 I A C n (nat_lit 1) ec1702_3440_1_306 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1259078144)) (ec1702_3440_1_3934 I A C n))) (ec1702_3440_1_2700 I A C n (ec1702_3440_1_1165 I A C n) ec1702_3440_1_977 (nat_lit 128) (ec1702_3440_1_2695 I A C n ec1702_3440_1_222 (ec1702_3440_1_1165 I A C n) (ec1702_3440_1_1686 I A C n) (ec1702_3440_1_2698 I A C n))) (ec1702_3440_1_5817 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5851 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_2693 I A C n) (Nat.mul (Nat.succ (nat_lit 65535)) ec1702_3440_1_1521) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_2707 I A C n ec1702_3440_1_1521 Bool.false (nat_lit 65535) (ec1702_3440_1_5848 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5856 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_2693 I A C n) ec1702_3440_1_2031 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_2693 I A C n) (Nat.add ec1702_3440_1_1625 ec1702_3440_1_2031) (Bool.or Bool.false Bool.true) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec1702_3440_1_2693 I A C n) ec1702_3440_1_1625 ec1702_3440_1_2031 Bool.false Bool.true (ec1702_3440_1_5851 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5861 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @Eq.{1} Real (ec1702_3440_1_2074 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec1702_3440_1_1354 I A C) (ec1702_3440_1_1147 n)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4466 I A C n) (Nat.add ec1702_3440_1_2838 ec1702_3440_1_3323) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec1702_3440_1_4466 I A C n) (ec1702_3440_1_2074 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec1702_3440_1_1354 I A C) (ec1702_3440_1_1147 n)) ec1702_3440_1_2838 ec1702_3440_1_3323 (ec1702_3440_1_4463 I A C n ec1702_3440_1_1725 (ec1702_3440_1_2074 I A C n) (ec1702_3440_1_4424 I A C n) (ec1702_3440_1_4674 I A C n)) (ec1702_3440_1_5732 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5865 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4556 I A C n) (ec1702_3440_1_331 I A C) ec1702_3440_1_2051 → @LE.le.{0} Real Real.instLE (ec1702_3440_1_1234 n) (ec1702_3440_1_331 I A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4556 I A C n) (Nat.add ec1702_3440_1_2000 ec1702_3440_1_2051) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4561 I A C n (ec1702_3440_1_1234 n) (ec1702_3440_1_331 I A C) ec1702_3440_1_2000 ec1702_3440_1_2051 (ec1702_3440_1_5824 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5866 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4556 I A C n) (ec1702_3440_1_1582 I A C n) ec1702_3440_1_2365 → @LE.le.{0} Real Real.instLE (ec1702_3440_1_560 I A C) (ec1702_3440_1_1582 I A C n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4556 I A C n) (Nat.add ec1702_3440_1_2127 ec1702_3440_1_2365) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4561 I A C n (ec1702_3440_1_560 I A C) (ec1702_3440_1_1582 I A C n) ec1702_3440_1_2127 ec1702_3440_1_2365 (ec1702_3440_1_5827 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5885 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4556 I A C n) (Nat.add ec1702_3440_1_2487 ec1702_3440_1_2753) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5835 I A C n (ec1702_3440_1_4659 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5886 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4466 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec1702_3440_1_60 n) ec1702_3440_1_1401) (Nat.add ec1702_3440_1_2566 ec1702_3440_1_2299) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5193 I A C n (ec1702_3440_1_5484 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5888 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4466 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec1702_3440_1_308 ec1702_3440_1_182)) (Nat.add ec1702_3440_1_2412 ec1702_3440_1_2406) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5427 I A C n (ec1702_3440_1_5278 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5889 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @LT.lt.{0} Real Real.instLT (ec1702_3440_1_1851 I A C n) (ec1702_3440_1_3787 I A C n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4466 I A C n) (Nat.add ec1702_3440_1_2639 ec1702_3440_1_2111) Bool.true :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5108 I A C n (ec1702_3440_1_5527 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5891 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4556 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8589934592) ec1702_3440_1_306)) (Nat.mul (nat_lit 8589934592) ec1702_3440_1_1935) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4565 I A C n ec1702_3440_1_306 ec1702_3440_1_1935 (nat_lit 8589934592) (ec1702_3440_1_5863 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5892 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4556 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec1702_3440_1_3612 I A C n) (ec1702_3440_1_1964 I A C)) (Nat.add ec1702_3440_1_2575 ec1702_3440_1_2675) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5461 I A C n (ec1702_3440_1_5227 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5897 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_2693 I A C n) (Nat.add ec1702_3440_1_1625 ec1702_3440_1_2031) (Bool.or Bool.false Bool.true) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_5856 I A ec_h0 ec_h2 C n H h (ec1702_3440_1_2707 I A C n ec1702_3440_1_1942 Bool.true (nat_lit 127) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec1702_3440_1_2693 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec1702_3440_1_1165 I A C n)) (ec1702_3440_1_1160 I A C n ec1702_3440_1_471) ec1702_3440_1_1128 ec1702_3440_1_1391 (ec1702_3440_1_2725 I A C n (ec1702_3440_1_1165 I A C n) ec1702_3440_1_901 (nat_lit 65536) (ec1702_3440_1_2696 I A C n ec1702_3440_1_222 (ec1702_3440_1_1165 I A C n) (ec1702_3440_1_1686 I A C n) (ec1702_3440_1_2698 I A C n))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec1702_3440_1_2693 I A C n) (ec1702_3440_1_1108 I A C n) ec1702_3440_1_471 ec1702_3440_1_792 ec1702_3440_1_845 (ec1702_3440_1_2695 I A C n ec1702_3440_1_127 (ec1702_3440_1_1108 I A C n) ec1702_3440_1_813 (ec1702_3440_1_3696 I A C n)) (ec1702_3440_1_2953 I A C n (nat_lit 1048576) (ec1702_3440_1_4049 I A C n))) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.true (ec1702_3440_1_1108 I A C n)).2.1 ((ec1702_3440_1_879 I A C n).1 (ec1702_3440_1_286 I A C) (ec1702_3440_1_4500 I A ec_h0 ec_h2 C n H h)))))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5908 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @Eq.{1} Real (ec1702_3440_1_3306 I A C n) (ec1702_3440_1_3304 I A C n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4556 I A C n) (Nat.add ec1702_3440_1_2795 ec1702_3440_1_2292) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4921 I A C n (ec1702_3440_1_5654 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5913 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4466 I A C n) ec1702_3440_1_165 ec1702_3440_1_2291 → @Eq.{1} Real ec1702_3440_1_165 ec1702_3440_1_839 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4466 I A C n) (Nat.add ec1702_3440_1_3295 ec1702_3440_1_2291) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4470 I A C n ec1702_3440_1_839 ec1702_3440_1_165 ec1702_3440_1_3295 ec1702_3440_1_2291 (ec1702_3440_1_5888 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5914 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → @LT.lt.{0} Real Real.instLT ec1702_3440_1_477 (ec1702_3440_1_1108 I A C n) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 1259078144) ec1702_3440_1_363 (ec1702_3440_1_2419 I A C n) (Nat.add ec1702_3440_1_1625 ec1702_3440_1_2031) ec1702_3440_1_477 (ec1702_3440_1_1108 I A C n) (Nat.mul (nat_lit 1345024) ec1702_3440_1_549) (ec1702_3440_1_424 ec1702_3440_1_127) (ec1702_3440_1_2953 I A C n (nat_lit 1345024) (ec1702_3440_1_4049 I A C n)) (ec1702_3440_1_2696 I A C n ec1702_3440_1_127 (ec1702_3440_1_1108 I A C n) ec1702_3440_1_813 (ec1702_3440_1_3696 I A C n)) (nat_lit 127) (@Eq.refl.{1} Bool Bool.true) (ec1702_3440_1_5897 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5915 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4556 I A C n) (Nat.mul (Nat.succ (nat_lit 147573952589676412927)) ec1702_3440_1_3418) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4562 I A C n ec1702_3440_1_3418 Bool.false (nat_lit 147573952589676412927) (ec1702_3440_1_5885 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5916 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4556 I A C n) (Nat.add ec1702_3440_1_2795 ec1702_3440_1_2292) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5908 I A C n (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec1702_3440_1_2959 n) (ec1702_3440_1_1429 I A C) (ec1702_3440_1_1412 I A C) (ec1702_3440_1_3306 I A C n) (ec1702_3440_1_3304 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec1702_3440_1_3306 I A C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec1702_3440_1_3304 I A C n)) (ec1702_3440_1_645 I A C))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5918 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4466 I A C n) (Nat.add ec1702_3440_1_2870 ec1702_3440_1_3370) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_5796 I A C n (ec1702_3440_1_300 (ec1702_3440_1_1288 I A C) (ec1702_3440_1_331 I A C) (ec1702_3440_1_4657 I A C) (ec1702_3440_1_538 (ec1702_3440_1_2282 I A C) ec1702_3440_1_2492 (ec1702_3440_1_1288 I A C) (ec1702_3440_1_535 I A C) ec1702_3440_1_1004 ec1702_3440_1_1007 (ec1702_3440_1_2569 I A C ec1702_3440_1_201 (ec1702_3440_1_1288 I A C) (ec1702_3440_1_1388 I A C) (ec1702_3440_1_2558 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec1702_3440_1_2547 I A C) (ec1702_3440_1_331 I A C) ec1702_3440_1_824 (nat_lit 2) (ec1702_3440_1_2550 I A C ec1702_3440_1_101 (ec1702_3440_1_331 I A C) ec1702_3440_1_765 (ec1702_3440_1_3640 I A C))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec1702_3440_1_2547 I A C) ec1702_3440_1_1782 ec1702_3440_1_1304 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec1702_3440_1_2547 I A C) (ec1702_3440_1_1288 I A C) (ec1702_3440_1_1023 I A C) ec1702_3440_1_980 ec1702_3440_1_1327 (ec1702_3440_1_2550 I A C ec1702_3440_1_201 (ec1702_3440_1_1288 I A C) (ec1702_3440_1_1388 I A C) (ec1702_3440_1_2558 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec1702_3440_1_2547 I A C) (ec1702_3440_1_331 I A C) ec1702_3440_1_306 ec1702_3440_1_827 ec1702_3440_1_585 (ec1702_3440_1_3878 I A C) (ec1702_3440_1_2569 I A C (nat_lit 1) ec1702_3440_1_306 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec1702_3440_1_3880 I A C))) (ec1702_3440_1_1033 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec1702_3440_1_2547 I A C) ec1702_3440_1_306 (ec1702_3440_1_331 I A C) ec1702_3440_1_499 ec1702_3440_1_827 (ec1702_3440_1_2550 I A C (nat_lit 1) ec1702_3440_1_306 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec1702_3440_1_3880 I A C)) (ec1702_3440_1_3878 I A C) ((ec1702_3440_1_211 I A C).2 (ec1702_3440_1_4514 I A ec_h0 ec_h2 C n H h))))))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5919 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec1702_3440_1_306 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4556 I A C n) (Nat.add (nat_lit 0) ec1702_3440_1_1918) Bool.true :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4563 I A C n OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec1702_3440_1_306 (nat_lit 0) ec1702_3440_1_1918 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec1702_3440_1_4556 I A C n)) (ec1702_3440_1_5864 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5920 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4556 I A C n) (Nat.add (nat_lit 0) ec1702_3440_1_1918) Bool.true :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5919 I A C n OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5923 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4556 I A C n) (ec1702_3440_1_1234 n) ec1702_3440_1_1981 → @LT.lt.{0} Real Real.instLT ec1702_3440_1_495 (ec1702_3440_1_1234 n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4556 I A C n) (Nat.add ec1702_3440_1_1971 ec1702_3440_1_1981) Bool.true :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4563 I A C n ec1702_3440_1_495 (ec1702_3440_1_1234 n) ec1702_3440_1_1971 ec1702_3440_1_1981 (ec1702_3440_1_5891 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5924 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @Eq.{1} Real (ec1702_3440_1_3612 I A C n) (ec1702_3440_1_3581 I A C n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4556 I A C n) (Nat.add ec1702_3440_1_2577 ec1702_3440_1_3536) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5473 I A C n (ec1702_3440_1_5287 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5926 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @Eq.{1} Real (ec1702_3440_1_2708 I A C n) (ec1702_3440_1_2335 I A C n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4556 I A C n) (Nat.add ec1702_3440_1_2706 ec1702_3440_1_2379) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5194 I A C n (ec1702_3440_1_5539 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5927 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4556 I A C n) (Nat.add ec1702_3440_1_2577 ec1702_3440_1_3536) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5924 I A C n (ec1702_3440_1_3582 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5934 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4556 I A C n) (Nat.add ec1702_3440_1_2706 ec1702_3440_1_2379) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5926 I A C n (ec1702_3440_1_4124 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5939 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_3109 I A C n) (Nat.add ec1702_3440_1_996 ec1702_3440_1_965) Bool.true :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_3129 I A C n ec1702_3440_1_477 (ec1702_3440_1_1108 I A C n) ec1702_3440_1_996 ec1702_3440_1_965 (ec1702_3440_1_3294 I A C n (nat_lit 1345024) (ec1702_3440_1_4336 I A C n)) (ec1702_3440_1_3103 I A C n ec1702_3440_1_5 (ec1702_3440_1_1108 I A C n) ec1702_3440_1_774 (ec1702_3440_1_4119 I A C n)) (ec1702_3440_1_5914 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5943 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @LE.le.{0} Real Real.instLE ec1702_3440_1_1332 (ec1702_3440_1_60 n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4466 I A C n) (Nat.add ec1702_3440_1_2040 ec1702_3440_1_2566) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5600 I A C n (ec1702_3440_1_5121 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5945 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4466 I A C n) (Nat.mul (Nat.succ (nat_lit 127)) ec1702_3440_1_3741) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_4472 I A C n ec1702_3440_1_3741 Bool.false (nat_lit 127) (ec1702_3440_1_5918 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5947 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_3109 I A C n) ec1702_3440_1_2928 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_3109 I A C n) (Nat.add ec1702_3440_1_1566 ec1702_3440_1_2928) (Bool.or Bool.true Bool.true) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_3124 I A C n ec1702_3440_1_1566 ec1702_3440_1_2928 Bool.true Bool.true (ec1702_3440_1_5939 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5956 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4556 I A C n) (Nat.mul (Nat.succ (nat_lit 36893488147419103231)) ec1702_3440_1_3383) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4562 I A C n ec1702_3440_1_3383 Bool.false (nat_lit 36893488147419103231) (ec1702_3440_1_5916 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5958 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4556 I A C n) (Nat.mul (Nat.succ (nat_lit 11488083564568328951063872798718)) ec1702_3440_1_1993) Bool.true :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4562 I A C n ec1702_3440_1_1993 Bool.true (nat_lit 11488083564568328951063872798718) (ec1702_3440_1_5920 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5962 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @Eq.{1} Real ec1702_3440_1_167 ec1702_3440_1_1342 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4466 I A C n) (Nat.add ec1702_3440_1_2259 ec1702_3440_1_2345) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5486 I A C n (ec1702_3440_1_5353 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5963 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4466 I A C n) (Nat.add ec1702_3440_1_2259 ec1702_3440_1_2345) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5962 I A C n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5965 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4556 I A C n) (Nat.mul (Nat.succ (nat_lit 36893488147419103231)) ec1702_3440_1_3761) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4562 I A C n ec1702_3440_1_3761 Bool.false (nat_lit 36893488147419103231) (ec1702_3440_1_5927 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5967 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4466 I A C n) (Nat.add ec1702_3440_1_2040 ec1702_3440_1_2566) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_5943 I A C n (ec1702_3440_1_4499 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5970 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4556 I A C n) (Nat.mul (Nat.succ (nat_lit 1069911156275153993727)) ec1702_3440_1_3384) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4562 I A C n ec1702_3440_1_3384 Bool.false (nat_lit 1069911156275153993727) (ec1702_3440_1_5934 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5975 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4466 I A C n) (Nat.add ec1702_3440_1_2838 ec1702_3440_1_3323) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_5861 I A C n ((ec1702_3440_1_1834 I A C n).2.2.2.2.2.2.2.2.2.2.1 (ec1702_3440_1_4721 I A ec_h0 ec_h2 C n H h))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5978 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @LE.le.{0} Real Real.instLE ec1702_3440_1_1395 ec1702_3440_1_291 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4466 I A C n) (Nat.add ec1702_3440_1_2314 ec1702_3440_1_2484) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5510 I A C n (ec1702_3440_1_5337 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5979 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4466 I A C n) (Nat.add ec1702_3440_1_2314 ec1702_3440_1_2484) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5978 I A C n ec1702_3440_1_899

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5986 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4466 I A C n) (Nat.mul (Nat.succ (nat_lit 2303)) ec1702_3440_1_3239) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4472 I A C n ec1702_3440_1_3239 Bool.false (nat_lit 2303) (ec1702_3440_1_5963 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5993 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4466 I A C n) (Nat.mul (Nat.succ (nat_lit 2303)) ec1702_3440_1_3232) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_4472 I A C n ec1702_3440_1_3232 Bool.false (nat_lit 2303) (ec1702_3440_1_5967 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5998 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4466 I A C n) (Nat.mul (Nat.succ (nat_lit 127)) ec1702_3440_1_3712) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_4472 I A C n ec1702_3440_1_3712 Bool.false (nat_lit 127) (ec1702_3440_1_5975 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5999 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4466 I A C n) (Nat.mul (Nat.succ (nat_lit 8)) ec1702_3440_1_3280) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4472 I A C n ec1702_3440_1_3280 Bool.false (nat_lit 8) (ec1702_3440_1_5979 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6000 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4556 I A C n) ec1702_3440_1_3449 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4556 I A C n) (Nat.add ec1702_3440_1_3407 ec1702_3440_1_3449) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4567 I A C n ec1702_3440_1_3407 ec1702_3440_1_3449 Bool.false Bool.false (ec1702_3440_1_5970 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6003 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4466 I A C n) ec1702_3440_1_3257 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4466 I A C n) (Nat.add ec1702_3440_1_3259 ec1702_3440_1_3257) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4471 I A C n ec1702_3440_1_3259 ec1702_3440_1_3257 Bool.false Bool.false (ec1702_3440_1_5986 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6008 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @LT.lt.{0} Real Real.instLT (ec1702_3440_1_1612 I A C) ec1702_3440_1_306 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4556 I A C n) (Nat.add ec1702_3440_1_2894 ec1702_3440_1_1918) Bool.true :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4563 I A C n (ec1702_3440_1_1612 I A C) ec1702_3440_1_306 ec1702_3440_1_2894 ec1702_3440_1_1918 (ec1702_3440_1_4565 I A C n (ec1702_3440_1_1526 I A C) ec1702_3440_1_2883 (nat_lit 18446744073709551616) (ec1702_3440_1_4559 I A C n ec1702_3440_1_1824 (ec1702_3440_1_1526 I A C) (ec1702_3440_1_4533 I A C n) (ec1702_3440_1_4557 I A C n))) (ec1702_3440_1_5864 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6014 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4466 I A C n) ec1702_3440_1_2131 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4466 I A C n) (Nat.add ec1702_3440_1_3302 ec1702_3440_1_2131) (Bool.or Bool.false Bool.true) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4471 I A C n ec1702_3440_1_3302 ec1702_3440_1_2131 Bool.false Bool.true (ec1702_3440_1_5999 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6016 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @LT.lt.{0} Real Real.instLT (ec1702_3440_1_2651 I A C n) (ec1702_3440_1_1799 I A C n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4556 I A C n) (Nat.add ec1702_3440_1_2796 ec1702_3440_1_2260) Bool.true :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5138 I A C n (ec1702_3440_1_5697 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6017 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4466 I A C n) ec1702_3440_1_3758 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4466 I A C n) (Nat.add ec1702_3440_1_3719 ec1702_3440_1_3758) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_4471 I A C n ec1702_3440_1_3719 ec1702_3440_1_3758 Bool.false Bool.false (ec1702_3440_1_5998 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6039 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @Eq.{1} Real ec1702_3440_1_1332 ec1702_3440_1_165 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4466 I A C n) (Nat.add ec1702_3440_1_2298 ec1702_3440_1_2050) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5436 I A C n (ec1702_3440_1_5562 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6040 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4466 I A C n) (Nat.add ec1702_3440_1_2298 ec1702_3440_1_2050) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_6039 I A C n ec1702_3440_1_1508

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6046 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4466 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec1702_3440_1_3624 I A C n) ec1702_3440_1_1401) (Nat.add ec1702_3440_1_2201 ec1702_3440_1_2299) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5528 I A C n (ec1702_3440_1_5484 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6051 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4466 I A C n) (Nat.mul (Nat.succ (nat_lit 2303)) ec1702_3440_1_3137) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4472 I A C n ec1702_3440_1_3137 Bool.false (nat_lit 2303) (ec1702_3440_1_6040 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6058 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4466 I A C n) (Nat.add ec1702_3440_1_3420 ec1702_3440_1_3541) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5707 I A C n (ec1702_3440_1_5298 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6069 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4379 I A C n) (Nat.add ec1702_3440_1_2937 ec1702_3440_1_3287) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5708 I A C n (ec1702_3440_1_5324 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6071 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4556 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec1702_3440_1_2708 I A C n) (ec1702_3440_1_2849 I A C n)) (Nat.add ec1702_3440_1_2379 ec1702_3440_1_2494) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5590 I A C n (ec1702_3440_1_5480 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6072 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4466 I A C n) ec1702_3440_1_3636 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4466 I A C n) (Nat.add ec1702_3440_1_3178 ec1702_3440_1_3636) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4471 I A C n ec1702_3440_1_3178 ec1702_3440_1_3636 Bool.false Bool.false (ec1702_3440_1_6051 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6074 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @Eq.{1} Real ec1702_3440_1_1342 ec1702_3440_1_306 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4466 I A C n) (Nat.add ec1702_3440_1_1985 ec1702_3440_1_2238) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5625 I A C n (ec1702_3440_1_5448 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6075 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4466 I A C n) (Nat.add ec1702_3440_1_1985 ec1702_3440_1_2238) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_6074 I A C n ec1702_3440_1_1706

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6081 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4466 I A C n) ec1702_3440_1_4115 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4466 I A C n) (Nat.add ec1702_3440_1_3925 ec1702_3440_1_4115) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4471 I A C n ec1702_3440_1_3925 ec1702_3440_1_4115 Bool.false Bool.false (ec1702_3440_1_6058 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6082 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4379 I A C n) (Nat.add ec1702_3440_1_3678 ec1702_3440_1_3671) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_5516 I A ec_h0 ec_h2 C n H h (ec1702_3440_1_5577 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6083 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4466 I A C n) (Nat.mul (Nat.succ (nat_lit 7137)) ec1702_3440_1_3082) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4472 I A C n ec1702_3440_1_3082 Bool.false (nat_lit 7137) (ec1702_3440_1_6075 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6087 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @LE.le.{0} Real Real.instLE (ec1702_3440_1_2773 I A C n) (ec1702_3440_1_2849 I A C n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4556 I A C n) (Nat.add ec1702_3440_1_2491 ec1702_3440_1_2494) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5634 I A C n (ec1702_3440_1_5480 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6091 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4466 I A C n) ec1702_3440_1_3389 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4466 I A C n) (Nat.add ec1702_3440_1_3123 ec1702_3440_1_3389) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4471 I A C n ec1702_3440_1_3123 ec1702_3440_1_3389 Bool.false Bool.false (ec1702_3440_1_6083 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6105 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @LE.le.{0} Real Real.instLE (ec1702_3440_1_3624 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec1702_3440_1_2074 I A C n) ec1702_3440_1_1401) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4466 I A C n) (Nat.add ec1702_3440_1_2142 ec1702_3440_1_3393) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5532 I A C n (ec1702_3440_1_5665 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6109 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4379 I A C n) (Nat.add ec1702_3440_1_3085 ec1702_3440_1_3638) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_5599 I A ec_h0 ec_h2 C n H h (ec1702_3440_1_5624 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6120 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4556 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec1702_3440_1_1108 I A C n) (ec1702_3440_1_331 I A C)) (Nat.add ec1702_3440_1_2612 ec1702_3440_1_2051) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5385 I A C n (ec1702_3440_1_5804 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6128 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4379 I A C n) ec1702_3440_1_4051 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4379 I A C n) (Nat.add ec1702_3440_1_3896 ec1702_3440_1_4051) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_4382 I A C n ec1702_3440_1_3896 ec1702_3440_1_4051 Bool.false Bool.false (ec1702_3440_1_6109 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6142 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4556 I A C n) (Nat.add ec1702_3440_1_2491 ec1702_3440_1_2494) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_6087 I A C n (OAI.NumberTheory.Transcendence.Arith.Scl.Project.posLe (ec1702_3440_1_2708 I A C n) ec1702_3440_1_446 n (ec1702_3440_1_2773 I A C n) (ec1702_3440_1_2849 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.scale (ec1702_3440_1_2708 I A C n) (nat_lit 10) ec1702_3440_1_306 (ec1702_3440_1_2708 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec1702_3440_1_2854 I A C n ec1702_3440_1_306) (ec1702_3440_1_2708 I A C n) (ec1702_3440_1_2935 I A C n) (ec1702_3440_1_2731 I A C n ec1702_3440_1_306 (ec1702_3440_1_2935 I A C n) ec1702_3440_1_306 (ec1702_3440_1_2935 I A C n) (ec1702_3440_1_4189 I A C n) ec1702_3440_1_395 (ec1702_3440_1_2950 I A C n)) (ec1702_3440_1_4189 I A C n))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec1702_3440_1_2854 I A C n n) (ec1702_3440_1_2849 I A C n) (ec1702_3440_1_3028 I A C n) (ec1702_3440_1_2731 I A C n n (ec1702_3440_1_2935 I A C n) (ec1702_3440_1_1043 n) (ec1702_3440_1_3028 I A C n) (ec1702_3440_1_4189 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single n) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR n (ec1702_3440_1_2935 I A C n) ec1702_3440_1_306 (ec1702_3440_1_2935 I A C n) (ec1702_3440_1_2950 I A C n))) (ec1702_3440_1_4438 I A C n)) ((ec1702_3440_1_1501 I A C (ec1702_3440_1_1771 n)).1 (ec1702_3440_1_4517 I A ec_h0 ec_h2 C n H h) (ec1702_3440_1_4535 I A ec_h0 ec_h2 C n H h)) (ec1702_3440_1_3160 I A ec_h0 ec_h2 C n H h))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6150 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4219 I A C n) (Nat.add ec1702_3440_1_3718 ec1702_3440_1_4007) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_5635 I A ec_h0 ec_h2 C n H h (ec1702_3440_1_5688 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6155 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4556 I A C n) (Nat.mul (Nat.succ (nat_lit 110680464442257309695)) ec1702_3440_1_3336) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_4562 I A C n ec1702_3440_1_3336 Bool.false (nat_lit 110680464442257309695) (ec1702_3440_1_6142 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6165 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4556 I A C n) ec1702_3440_1_3892 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4556 I A C n) (Nat.add ec1702_3440_1_3355 ec1702_3440_1_3892) (Bool.or Bool.false Bool.true) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_4567 I A C n ec1702_3440_1_3355 ec1702_3440_1_3892 Bool.false Bool.true (ec1702_3440_1_6155 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6169 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @Eq.{1} Real ec1702_3440_1_165 ec1702_3440_1_839 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4466 I A C n) (Nat.add ec1702_3440_1_3295 ec1702_3440_1_2291) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5913 I A C n (ec1702_3440_1_5396 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6170 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4466 I A C n) (Nat.add ec1702_3440_1_3295 ec1702_3440_1_2291) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_6169 I A C n ec1702_3440_1_892

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6180 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4466 I A C n) (Nat.mul (Nat.succ (nat_lit 2303)) ec1702_3440_1_3627) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4472 I A C n ec1702_3440_1_3627 Bool.false (nat_lit 2303) (ec1702_3440_1_6170 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6182 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_3109 I A C n) (Nat.add ec1702_3440_1_1566 ec1702_3440_1_2928) (Bool.or Bool.true Bool.true) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_5947 I A ec_h0 ec_h2 C n H h (ec1702_3440_1_5402 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6194 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → @LT.lt.{0} Real Real.instLT ec1702_3440_1_434 (ec1702_3440_1_1582 I A C n) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 9889804) ec1702_3440_1_615 (ec1702_3440_1_2968 I A C n) (Nat.add ec1702_3440_1_1566 ec1702_3440_1_2928) ec1702_3440_1_434 (ec1702_3440_1_1582 I A C n) (Nat.mul (nat_lit 2472448) ec1702_3440_1_830) (ec1702_3440_1_653 ec1702_3440_1_381) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec1702_3440_1_3109 I A C n) ec1702_3440_1_306 ec1702_3440_1_830 (nat_lit 2472448) (ec1702_3440_1_3103 I A C n (nat_lit 1) ec1702_3440_1_306 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9889804)) (ec1702_3440_1_4257 I A C n))) (ec1702_3440_1_3114 I A C n ec1702_3440_1_381 (ec1702_3440_1_1582 I A C n) (ec1702_3440_1_2123 I A C n) (ec1702_3440_1_3113 I A C n)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec1702_3440_1_6182 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6197 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @LE.le.{0} Real Real.instLE (ec1702_3440_1_560 I A C) (ec1702_3440_1_1582 I A C n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4556 I A C n) (Nat.add ec1702_3440_1_2127 ec1702_3440_1_2365) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5866 I A C n (ec1702_3440_1_5602 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6200 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_3424 I A C n) (Nat.add ec1702_3440_1_995 ec1702_3440_1_1177) Bool.true :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec1702_3440_1_3424 I A C n) ec1702_3440_1_434 (ec1702_3440_1_1582 I A C n) ec1702_3440_1_995 ec1702_3440_1_1177 (ec1702_3440_1_3549 I A C n (nat_lit 2472448) (ec1702_3440_1_4425 I A C n)) (ec1702_3440_1_3428 I A C n ec1702_3440_1_353 (ec1702_3440_1_1582 I A C n) (ec1702_3440_1_2932 I A C n) (ec1702_3440_1_3427 I A C n)) (ec1702_3440_1_6194 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6202 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_3424 I A C n) ec1702_3440_1_2930 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_3424 I A C n) (Nat.add ec1702_3440_1_1704 ec1702_3440_1_2930) (Bool.or Bool.true Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_3432 I A C n ec1702_3440_1_1704 ec1702_3440_1_2930 Bool.true Bool.false (ec1702_3440_1_6200 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6206 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @Eq.{1} Real (ec1702_3440_1_1822 I A C n) (ec1702_3440_1_1799 I A C n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4556 I A C n) (Nat.add ec1702_3440_1_2233 ec1702_3440_1_2126) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5736 I A C n (ec1702_3440_1_5775 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6209 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4556 I A C n) (Nat.add ec1702_3440_1_2233 ec1702_3440_1_2126) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_6206 I A C n (ec1702_3440_1_4408 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6214 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4379 I A C n) (Nat.add ec1702_3440_1_1959 ec1702_3440_1_3725) (Bool.or Bool.true Bool.false) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5290 I A C n (ec1702_3440_1_6069 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6215 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @LT.lt.{0} Real Real.instLT (ec1702_3440_1_1822 I A C n) (ec1702_3440_1_3779 I A C n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4556 I A C n) (Nat.add ec1702_3440_1_2109 ec1702_3440_1_2151) Bool.true :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5806 I A C n (ec1702_3440_1_5738 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6216 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4556 I A C n) (Nat.mul (Nat.succ (nat_lit 18446744073709551615)) ec1702_3440_1_3131) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4562 I A C n ec1702_3440_1_3131 Bool.false (nat_lit 18446744073709551615) (ec1702_3440_1_6209 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6217 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @LE.le.{0} Real Real.instLE (ec1702_3440_1_1147 n) (ec1702_3440_1_183 n ec1702_3440_1_1401) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4466 I A C n) (Nat.add ec1702_3440_1_1944 ec1702_3440_1_3297) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5661 I A C n (ec1702_3440_1_5886 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6219 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4379 I A C n) ec1702_3440_1_4194 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4379 I A C n) (Nat.add ec1702_3440_1_3840 ec1702_3440_1_4194) (Bool.or Bool.true Bool.false) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4382 I A C n ec1702_3440_1_3840 ec1702_3440_1_4194 Bool.true Bool.false (ec1702_3440_1_6214 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6220 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4556 I A C n) (Nat.add ec1702_3440_1_2127 ec1702_3440_1_2365) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_6197 I A C n (ec1702_3440_1_4412 I A C n (ec1702_3440_1_4514 I A ec_h0 ec_h2 C n H h) (ec1702_3440_1_4647 I A ec_h0 ec_h2 C n H h))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6223 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4556 I A C n) ec1702_3440_1_3402 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4556 I A C n) (Nat.add ec1702_3440_1_3165 ec1702_3440_1_3402) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4567 I A C n ec1702_3440_1_3165 ec1702_3440_1_3402 Bool.false Bool.false (ec1702_3440_1_6216 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6225 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4556 I A C n) (Nat.mul (Nat.succ (nat_lit 133738894534394249215)) ec1702_3440_1_3181) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_4562 I A C n ec1702_3440_1_3181 Bool.false (nat_lit 133738894534394249215) (ec1702_3440_1_6220 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6234 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_3424 I A C n) (Nat.add ec1702_3440_1_1704 ec1702_3440_1_2930) (Bool.or Bool.true Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_6202 I A ec_h0 ec_h2 C n H h (ec1702_3440_1_3432 I A C n ec1702_3440_1_1600 ec1702_3440_1_2164 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec1702_3440_1_3424 I A C n) ec1702_3440_1_478 (ec1702_3440_1_1037 n) ec1702_3440_1_913 ec1702_3440_1_1053 (ec1702_3440_1_3549 I A C n (nat_lit 11) (ec1702_3440_1_4425 I A C n)) (ec1702_3440_1_3428 I A C n ec1702_3440_1_235 (ec1702_3440_1_1037 n) (ec1702_3440_1_2520 I A C n) (ec1702_3440_1_4093 I A C n)) (ec1702_3440_1_4647 I A ec_h0 ec_h2 C n H h)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec1702_3440_1_3424 I A C n) (ec1702_3440_1_2043 I A C n) (ec1702_3440_1_2002 I A C n) ec1702_3440_1_1731 ec1702_3440_1_990 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec1702_3440_1_3424 I A C n) (ec1702_3440_1_1582 I A C n) (ec1702_3440_1_1037 n) ec1702_3440_1_1194 ec1702_3440_1_1114 (ec1702_3440_1_3426 I A C n ec1702_3440_1_353 (ec1702_3440_1_1582 I A C n) (ec1702_3440_1_2932 I A C n) (ec1702_3440_1_3427 I A C n)) (ec1702_3440_1_3426 I A C n ec1702_3440_1_235 (ec1702_3440_1_1037 n) (ec1702_3440_1_2520 I A C n) (ec1702_3440_1_4093 I A C n))) (ec1702_3440_1_3428 I A C n ec1702_3440_1_75 (ec1702_3440_1_2002 I A C n) ec1702_3440_1_852 (ec1702_3440_1_4292 I A C n)) (ec1702_3440_1_4507 I A C n)))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6238 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @LE.le.{0} Real Real.instLE (ec1702_3440_1_1234 n) (ec1702_3440_1_331 I A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4556 I A C n) (Nat.add ec1702_3440_1_2000 ec1702_3440_1_2051) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5865 I A C n (ec1702_3440_1_5804 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6239 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4556 I A C n) (Nat.add ec1702_3440_1_2000 ec1702_3440_1_2051) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_6238 I A C n (ec1702_3440_1_508 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6241 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @Eq.{1} Real (ec1702_3440_1_3779 I A C n) (ec1702_3440_1_3763 I A C n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4556 I A C n) (Nat.add ec1702_3440_1_2139 ec1702_3440_1_3392) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5781 I A C n (ec1702_3440_1_5892 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6242 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4466 I A C n) (Nat.add ec1702_3440_1_1944 ec1702_3440_1_3297) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_6217 I A C n (ec1702_3440_1_300 (ec1702_3440_1_1037 n) n (ec1702_3440_1_4675 I A ec_h0 ec_h2 C n H h) (ec1702_3440_1_538 (ec1702_3440_1_1911 n) ec1702_3440_1_2492 (ec1702_3440_1_1037 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) n) ec1702_3440_1_1004 ec1702_3440_1_1007 (ec1702_3440_1_2155 n ec1702_3440_1_201 (ec1702_3440_1_1037 n) (ec1702_3440_1_1182 n) (ec1702_3440_1_2162 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec1702_3440_1_2188 n) n ec1702_3440_1_824 (nat_lit 2) (ec1702_3440_1_2207 n ec1702_3440_1_101 n ec1702_3440_1_765 (ec1702_3440_1_3460 n))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec1702_3440_1_2188 n) ec1702_3440_1_1782 ec1702_3440_1_1304 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec1702_3440_1_2188 n) (ec1702_3440_1_1037 n) (ec1702_3440_1_444 n) ec1702_3440_1_980 ec1702_3440_1_1327 (ec1702_3440_1_2207 n ec1702_3440_1_201 (ec1702_3440_1_1037 n) (ec1702_3440_1_1182 n) (ec1702_3440_1_2162 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec1702_3440_1_2188 n) n ec1702_3440_1_306 ec1702_3440_1_827 ec1702_3440_1_585 (ec1702_3440_1_3736 n) (ec1702_3440_1_2155 n (nat_lit 1) ec1702_3440_1_306 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec1702_3440_1_3734 n))) (ec1702_3440_1_459 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec1702_3440_1_2188 n) ec1702_3440_1_306 n ec1702_3440_1_499 ec1702_3440_1_827 (ec1702_3440_1_2207 n (nat_lit 1) ec1702_3440_1_306 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec1702_3440_1_3734 n)) (ec1702_3440_1_3736 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 44) ec1702_3440_1_266 (ec1702_3440_1_1187 n) (Nat.add ec1702_3440_1_1262 ec1702_3440_1_884) ec1702_3440_1_306 n ec1702_3440_1_327 ec1702_3440_1_562 (ec1702_3440_1_3155 n) (ec1702_3440_1_1428 n ec1702_3440_1_158 n ec1702_3440_1_688 (ec1702_3440_1_1432 n)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec1702_3440_1_1434 n) ec1702_3440_1_1262 ec1702_3440_1_884 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec1702_3440_1_1434 n) ec1702_3440_1_446 n ec1702_3440_1_590 ec1702_3440_1_587 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec1702_3440_1_1434 n) ec1702_3440_1_306 ec1702_3440_1_406 (nat_lit 10) (ec1702_3440_1_1428 n (nat_lit 1) ec1702_3440_1_306 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44)) (ec1702_3440_1_2688 n))) (ec1702_3440_1_1423 n ec1702_3440_1_158 n ec1702_3440_1_688 (ec1702_3440_1_1432 n)) (ec1702_3440_1_3160 I A ec_h0 ec_h2 C n H h)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec1702_3440_1_1434 n) ec1702_3440_1_598 Bool.true (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec1702_3440_1_1434 n) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec1702_3440_1_306 (nat_lit 0) ec1702_3440_1_327 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec1702_3440_1_1434 n)) (ec1702_3440_1_3155 n) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))))))))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6243 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4556 I A C n) (Nat.add ec1702_3440_1_2139 ec1702_3440_1_3392) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_6241 I A C n (ec1702_3440_1_3757 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6247 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @LE.le.{0} Real Real.instLE (ec1702_3440_1_3787 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec1702_3440_1_3624 I A C n) ec1702_3440_1_1401) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4466 I A C n) (Nat.add ec1702_3440_1_2101 ec1702_3440_1_3195) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5573 I A C n (ec1702_3440_1_6046 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6248 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → @LT.lt.{0} Real Real.instLT ec1702_3440_1_416 (ec1702_3440_1_2002 I A C n) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_786 (ec1702_3440_1_3335 I A C n) (Nat.add ec1702_3440_1_1704 ec1702_3440_1_2930) ec1702_3440_1_416 (ec1702_3440_1_2002 I A C n) ec1702_3440_1_907 ec1702_3440_1_992 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec1702_3440_1_3424 I A C n) ec1702_3440_1_306 ec1702_3440_1_687 (nat_lit 2472459) (ec1702_3440_1_3428 I A C n (nat_lit 1) ec1702_3440_1_306 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9889848)) (ec1702_3440_1_4397 I A C n))) (ec1702_3440_1_3426 I A C n ec1702_3440_1_75 (ec1702_3440_1_2002 I A C n) ec1702_3440_1_852 (ec1702_3440_1_4292 I A C n)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec1702_3440_1_6234 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6249 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4556 I A C n) (Nat.mul (Nat.succ (nat_lit 1337388945343942492159)) ec1702_3440_1_3013) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_4562 I A C n ec1702_3440_1_3013 Bool.false (nat_lit 1337388945343942492159) (ec1702_3440_1_6239 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6250 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4466 I A C n) (Nat.mul (Nat.succ (nat_lit 127)) ec1702_3440_1_3574) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_4472 I A C n ec1702_3440_1_3574 Bool.false (nat_lit 127) (ec1702_3440_1_6242 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6252 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4466 I A C n) (Nat.add ec1702_3440_1_3302 ec1702_3440_1_2131) (Bool.or Bool.false Bool.true) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_6014 I A C n (ec1702_3440_1_5683 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6253 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4556 I A C n) (Nat.mul (Nat.succ (nat_lit 18446744073709551615)) ec1702_3440_1_3659) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4562 I A C n ec1702_3440_1_3659 Bool.false (nat_lit 18446744073709551615) (ec1702_3440_1_6243 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6259 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4556 I A C n) (Nat.add ec1702_3440_1_2894 ec1702_3440_1_1918) Bool.true :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_6008 I A C n (ec1702_3440_1_5694 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6261 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4466 I A C n) ec1702_3440_1_4013 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4466 I A C n) (Nat.add ec1702_3440_1_3584 ec1702_3440_1_4013) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_4471 I A C n ec1702_3440_1_3584 ec1702_3440_1_4013 Bool.false Bool.false (ec1702_3440_1_6250 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6262 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4556 I A C n) ec1702_3440_1_3154 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4556 I A C n) (Nat.add ec1702_3440_1_3050 ec1702_3440_1_3154) (Bool.or Bool.false Bool.true) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_4567 I A C n ec1702_3440_1_3050 ec1702_3440_1_3154 Bool.false Bool.true (ec1702_3440_1_6249 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6269 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4466 I A C n) ec1702_3440_1_3806 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4466 I A C n) (Nat.add ec1702_3440_1_3603 ec1702_3440_1_3806) (Bool.or Bool.true Bool.false) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4471 I A C n ec1702_3440_1_3603 ec1702_3440_1_3806 Bool.true Bool.false (ec1702_3440_1_6252 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6273 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4556 I A C n) ec1702_3440_1_3773 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4556 I A C n) (Nat.add ec1702_3440_1_3669 ec1702_3440_1_3773) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4567 I A C n ec1702_3440_1_3669 ec1702_3440_1_3773 Bool.false Bool.false (ec1702_3440_1_6253 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6274 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4556 I A C n) ec1702_3440_1_2081 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4556 I A C n) (Nat.add ec1702_3440_1_3332 ec1702_3440_1_2081) (Bool.or Bool.true Bool.true) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_4567 I A C n ec1702_3440_1_3332 ec1702_3440_1_2081 Bool.true Bool.true (ec1702_3440_1_6259 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6275 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @LT.lt.{0} Real Real.instLT ec1702_3440_1_495 (ec1702_3440_1_1234 n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4556 I A C n) (Nat.add ec1702_3440_1_1971 ec1702_3440_1_1981) Bool.true :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5923 I A C n (ec1702_3440_1_5826 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6280 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4076 I A C n) (Nat.add ec1702_3440_1_946 ec1702_3440_1_1177) Bool.true :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_4080 I A C n ec1702_3440_1_416 (ec1702_3440_1_2002 I A C n) ec1702_3440_1_946 ec1702_3440_1_1177 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec1702_3440_1_4076 I A C n) ec1702_3440_1_306 ec1702_3440_1_722 (nat_lit 2472459) (ec1702_3440_1_4074 I A C n (nat_lit 1) ec1702_3440_1_306 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9889848)) (ec1702_3440_1_4649 I A C n))) (ec1702_3440_1_4075 I A C n ec1702_3440_1_353 (ec1702_3440_1_2002 I A C n) (ec1702_3440_1_3962 I A C n) (ec1702_3440_1_4077 I A C n)) (ec1702_3440_1_6248 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6282 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4076 I A C n) ec1702_3440_1_2206 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4076 I A C n) (Nat.add ec1702_3440_1_1694 ec1702_3440_1_2206) (Bool.or Bool.true Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_4081 I A C n ec1702_3440_1_1694 ec1702_3440_1_2206 Bool.true Bool.false (ec1702_3440_1_6280 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6286 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @Eq.{1} Real (ec1702_3440_1_3304 I A C n) (ec1702_3440_1_3520 I A C n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4556 I A C n) (Nat.add ec1702_3440_1_2288 ec1702_3440_1_3313) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5699 I A C n (ec1702_3440_1_6071 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6288 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4466 I A C n) (Nat.add ec1702_3440_1_3719 ec1702_3440_1_3758) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_6017 I A ec_h0 ec_h2 C n H h (ec1702_3440_1_5812 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6292 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4556 I A C n) (Nat.add ec1702_3440_1_2288 ec1702_3440_1_3313) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_6286 I A C n (ec1702_3440_1_1455 I A C (ec1702_3440_1_2959 n) (ec1702_3440_1_2919 n) (ec1702_3440_1_3304 I A C n) (ec1702_3440_1_3520 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec1702_3440_1_1672 I A C (ec1702_3440_1_2959 n)) (ec1702_3440_1_3304 I A C n) (ec1702_3440_1_3417 I A C n) (ec1702_3440_1_1443 I A C (ec1702_3440_1_2959 n) (ec1702_3440_1_1856 I A C) (ec1702_3440_1_3127 n) (ec1702_3440_1_3417 I A C n) (ec1702_3440_1_1468 I A C) (ec1702_3440_1_2980 n) (ec1702_3440_1_1683 I A C (ec1702_3440_1_3127 n) (ec1702_3440_1_3127 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec1702_3440_1_3127 n)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec1702_3440_1_2959 n) (ec1702_3440_1_1412 I A C) (ec1702_3440_1_3127 n) (ec1702_3440_1_1856 I A C) (ec1702_3440_1_3417 I A C n) (ec1702_3440_1_2980 n) (ec1702_3440_1_1468 I A C) (ec1702_3440_1_1466 I A C (ec1702_3440_1_3127 n) ec1702_3440_1_306 (ec1702_3440_1_3127 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec1702_3440_1_3127 n))))) (ec1702_3440_1_2560 I A C n (ec1702_3440_1_2008 n) (ec1702_3440_1_2708 I A C n) (ec1702_3440_1_2849 I A C n) (ec1702_3440_1_2739 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec1702_3440_1_2849 I A C n))) (ec1702_3440_1_2913 n))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6294 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @Eq.{1} Real (ec1702_3440_1_1582 I A C n) (ec1702_3440_1_1397 I A C n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4556 I A C n) (Nat.add ec1702_3440_1_2352 ec1702_3440_1_3250) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5649 I A C n (ec1702_3440_1_6120 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6295 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4556 I A C n) (Nat.mul (Nat.succ (nat_lit 36893488147419103231)) ec1702_3440_1_3632) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4562 I A C n ec1702_3440_1_3632 Bool.false (nat_lit 36893488147419103231) (ec1702_3440_1_6292 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6296 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4556 I A C n) (Nat.add ec1702_3440_1_2352 ec1702_3440_1_3250) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_6294 I A C n (ec1702_3440_1_4422 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6297 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4556 I A C n) (Nat.add ec1702_3440_1_3407 ec1702_3440_1_3449) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_6000 I A C n (ec1702_3440_1_5915 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6298 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4076 I A C n) (Nat.add ec1702_3440_1_1694 ec1702_3440_1_2206) (Bool.or Bool.true Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_6282 I A ec_h0 ec_h2 C n H h (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec1702_3440_1_4076 I A C n) (ec1702_3440_1_3581 I A C n) (ec1702_3440_1_3612 I A C n) ec1702_3440_1_1756 ec1702_3440_1_990 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec1702_3440_1_4076 I A C n) (ec1702_3440_1_3306 I A C n) (ec1702_3440_1_2002 I A C n) ec1702_3440_1_1114 ec1702_3440_1_1194 (ec1702_3440_1_4074 I A C n ec1702_3440_1_235 (ec1702_3440_1_3306 I A C n) (ec1702_3440_1_3681 I A C n) (ec1702_3440_1_4476 I A C n)) (ec1702_3440_1_4074 I A C n ec1702_3440_1_353 (ec1702_3440_1_2002 I A C n) (ec1702_3440_1_3962 I A C n) (ec1702_3440_1_4077 I A C n))) (ec1702_3440_1_4075 I A C n ec1702_3440_1_75 (ec1702_3440_1_3612 I A C n) ec1702_3440_1_852 (ec1702_3440_1_4597 I A C n)) (ec1702_3440_1_3582 I A C n))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6302 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4556 I A C n) ec1702_3440_1_3623 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4556 I A C n) (Nat.add ec1702_3440_1_3647 ec1702_3440_1_3623) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4567 I A C n ec1702_3440_1_3647 ec1702_3440_1_3623 Bool.false Bool.false (ec1702_3440_1_6295 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6303 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4556 I A C n) (Nat.mul (Nat.succ (nat_lit 133738894534394249215)) ec1702_3440_1_3604) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4562 I A C n ec1702_3440_1_3604 Bool.false (nat_lit 133738894534394249215) (ec1702_3440_1_6296 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6305 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4466 I A C n) (Nat.add ec1702_3440_1_3123 ec1702_3440_1_3389) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_6091 I A C n (ec1702_3440_1_5788 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6319 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4466 I A C n) (Nat.add ec1702_3440_1_3259 ec1702_3440_1_3257) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_6003 I A C n (ec1702_3440_1_5993 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6324 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4466 I A C n) ec1702_3440_1_4256 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4466 I A C n) (Nat.add ec1702_3440_1_3795 ec1702_3440_1_4256) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_4471 I A C n ec1702_3440_1_3795 ec1702_3440_1_4256 Bool.false Bool.false (ec1702_3440_1_6319 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6357 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4076 I A C n) (Nat.add ec1702_3440_1_1180 ec1702_3440_1_2951) (Bool.or Bool.true Bool.true) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_5053 I A ec_h0 ec_h2 C n H h (ec1702_3440_1_6298 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6358 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4556 I A C n) (Nat.add ec1702_3440_1_1971 ec1702_3440_1_1981) Bool.true :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_6275 I A C n (ec1702_3440_1_5424 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6362 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4556 I A C n) (Nat.mul (Nat.succ (nat_lit 1337388945343942492159)) ec1702_3440_1_2999) Bool.true :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_4562 I A C n ec1702_3440_1_2999 Bool.true (nat_lit 1337388945343942492159) (ec1702_3440_1_6358 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6370 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4556 I A C n) ec1702_3440_1_3229 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4556 I A C n) (Nat.add ec1702_3440_1_3029 ec1702_3440_1_3229) (Bool.or Bool.true Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_4567 I A C n ec1702_3440_1_3029 ec1702_3440_1_3229 Bool.true Bool.false (ec1702_3440_1_6362 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6377 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → @LT.lt.{0} Real Real.instLT ec1702_3440_1_416 (ec1702_3440_1_3612 I A C n) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_786 (ec1702_3440_1_4047 I A C n) (Nat.add ec1702_3440_1_1180 ec1702_3440_1_2951) ec1702_3440_1_416 (ec1702_3440_1_3612 I A C n) ec1702_3440_1_907 ec1702_3440_1_992 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec1702_3440_1_4076 I A C n) ec1702_3440_1_306 ec1702_3440_1_687 (nat_lit 2472459) (ec1702_3440_1_4075 I A C n (nat_lit 1) ec1702_3440_1_306 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9889848)) (ec1702_3440_1_4649 I A C n))) (ec1702_3440_1_4074 I A C n ec1702_3440_1_75 (ec1702_3440_1_3612 I A C n) ec1702_3440_1_852 (ec1702_3440_1_4597 I A C n)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec1702_3440_1_6357 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6383 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_3846 I A C n) (Nat.add ec1702_3440_1_713 ec1702_3440_1_772) Bool.true :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_3848 I A C n ec1702_3440_1_416 (ec1702_3440_1_3612 I A C n) ec1702_3440_1_713 ec1702_3440_1_772 (ec1702_3440_1_3851 I A C n ec1702_3440_1_306 ec1702_3440_1_625 (nat_lit 2472459) (ec1702_3440_1_3844 I A C n (nat_lit 1) ec1702_3440_1_306 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 182435421196911966792187904)) (ec1702_3440_1_4482 I A C n))) (ec1702_3440_1_3845 I A C n ec1702_3440_1_71 (ec1702_3440_1_3612 I A C n) ec1702_3440_1_682 (ec1702_3440_1_4367 I A C n)) (ec1702_3440_1_6377 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6384 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4379 I A C n) (Nat.add ec1702_3440_1_3896 ec1702_3440_1_4051) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_6128 I A ec_h0 ec_h2 C n H h (ec1702_3440_1_6082 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6387 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_3846 I A C n) (Nat.mul (Nat.succ (nat_lit 18446744073709551615)) ec1702_3440_1_1371) Bool.true :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_3850 I A C n ec1702_3440_1_1371 Bool.true (nat_lit 18446744073709551615) (ec1702_3440_1_6383 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6389 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_3846 I A C n) ec1702_3440_1_1032 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_3846 I A C n) (Nat.add ec1702_3440_1_1496 ec1702_3440_1_1032) (Bool.or Bool.true Bool.true) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_3852 I A C n ec1702_3440_1_1496 ec1702_3440_1_1032 Bool.true Bool.true (ec1702_3440_1_6387 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6394 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4466 I A C n) (Nat.add ec1702_3440_1_3465 ec1702_3440_1_4112) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_5621 I A ec_h0 ec_h2 C n H h (ec1702_3440_1_6288 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6397 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_3846 I A C n) (Nat.add ec1702_3440_1_1496 ec1702_3440_1_1032) (Bool.or Bool.true Bool.true) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_6389 I A ec_h0 ec_h2 C n H h (ec1702_3440_1_3850 I A C n ec1702_3440_1_721 Bool.true (nat_lit 45608818405739844278943742) (ec1702_3440_1_3848 I A C n OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec1702_3440_1_306 (nat_lit 0) ec1702_3440_1_552 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec1702_3440_1_3846 I A C n)) (ec1702_3440_1_4528 I A C n) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6403 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4556 I A C n) (Nat.add ec1702_3440_1_3165 ec1702_3440_1_3402) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_6223 I A C n (ec1702_3440_1_5956 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6404 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4466 I A C n) (Nat.add ec1702_3440_1_3178 ec1702_3440_1_3636) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_6072 I A C n (ec1702_3440_1_6180 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6411 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4556 I A C n) (Nat.add ec1702_3440_1_3332 ec1702_3440_1_2081) (Bool.or Bool.true Bool.true) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_6274 I A ec_h0 ec_h2 C n H h (ec1702_3440_1_5958 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6412 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4219 I A C n) (Nat.add ec1702_3440_1_3936 ec1702_3440_1_4248) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_6168 I A C n (ec1702_3440_1_6150 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6414 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4556 I A C n) (Nat.add ec1702_3440_1_3669 ec1702_3440_1_3773) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_6273 I A C n (ec1702_3440_1_5965 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6416 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4556 I A C n) ec1702_3440_1_3714 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4556 I A C n) (Nat.add ec1702_3440_1_3609 ec1702_3440_1_3714) (Bool.or Bool.true Bool.true) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_4567 I A C n ec1702_3440_1_3609 ec1702_3440_1_3714 Bool.true Bool.true (ec1702_3440_1_6411 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6418 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4556 I A C n) ec1702_3440_1_4091 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4556 I A C n) (Nat.add ec1702_3440_1_4108 ec1702_3440_1_4091) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4567 I A C n ec1702_3440_1_4108 ec1702_3440_1_4091 Bool.false Bool.false (ec1702_3440_1_6414 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6438 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4556 I A C n) (Nat.add ec1702_3440_1_3532 ec1702_3440_1_3826) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5559 I A C n (ec1702_3440_1_6403 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6440 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4379 I A C n) (Nat.add ec1702_3440_1_3840 ec1702_3440_1_4194) (Bool.or Bool.true Bool.false) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_6219 I A C n (ec1702_3440_1_6218 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6445 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4379 I A C n) ec1702_3440_1_4448 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4379 I A C n) (Nat.add ec1702_3440_1_4371 ec1702_3440_1_4448) (Bool.or Bool.true Bool.false) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4382 I A C n ec1702_3440_1_4371 ec1702_3440_1_4448 Bool.true Bool.false (ec1702_3440_1_6440 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6447 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4466 I A C n) (Nat.add ec1702_3440_1_3468 ec1702_3440_1_3918) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5619 I A C n (ec1702_3440_1_6404 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6454 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_3846 I A C n) (Nat.add ec1702_3440_1_1447 ec1702_3440_1_2007) (Bool.or Bool.true Bool.true) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_5831 I A ec_h0 ec_h2 C n H h (ec1702_3440_1_6397 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6456 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → @LE.le.{0} Real Real.instLE (ec1702_3440_1_1964 I A C) (ec1702_3440_1_3612 I A C n) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 182435421196911966792187904) ec1702_3440_1_330 (ec1702_3440_1_3825 I A C n) (Nat.add ec1702_3440_1_1447 ec1702_3440_1_2007) (ec1702_3440_1_1964 I A C) (ec1702_3440_1_3612 I A C n) (ec1702_3440_1_480 ec1702_3440_1_264) (ec1702_3440_1_426 ec1702_3440_1_71) (ec1702_3440_1_3845 I A C n ec1702_3440_1_264 (ec1702_3440_1_1964 I A C) (ec1702_3440_1_3677 I A C n) (ec1702_3440_1_3847 I A C n)) (ec1702_3440_1_3844 I A C n ec1702_3440_1_71 (ec1702_3440_1_3612 I A C n) ec1702_3440_1_682 (ec1702_3440_1_4367 I A C n)) (nat_lit 18446744073709551615) (@Eq.refl.{1} Bool Bool.true) Bool.true (ec1702_3440_1_6454 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6458 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4151 I A C n) (Nat.add ec1702_3440_1_824 ec1702_3440_1_585) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec1702_3440_1_4151 I A C n) (ec1702_3440_1_1964 I A C) (ec1702_3440_1_3612 I A C n) ec1702_3440_1_824 ec1702_3440_1_585 (ec1702_3440_1_4148 I A C n ec1702_3440_1_101 (ec1702_3440_1_1964 I A C) (ec1702_3440_1_3635 I A C n) (ec1702_3440_1_4521 I A C n)) (ec1702_3440_1_4662 I A C n) (ec1702_3440_1_6456 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6460 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4151 I A C n) (Nat.add ec1702_3440_1_1783 ec1702_3440_1_1331) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec1702_3440_1_4151 I A C n) ec1702_3440_1_1783 ec1702_3440_1_1331 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec1702_3440_1_4151 I A C n) (ec1702_3440_1_3779 I A C n) (ec1702_3440_1_3763 I A C n) ec1702_3440_1_980 ec1702_3440_1_1310 (ec1702_3440_1_4148 I A C n ec1702_3440_1_201 (ec1702_3440_1_3779 I A C n) (ec1702_3440_1_3791 I A C n) (ec1702_3440_1_4147 I A C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec1702_3440_1_4151 I A C n) (ec1702_3440_1_3612 I A C n) (ec1702_3440_1_1964 I A C) ec1702_3440_1_585 ec1702_3440_1_827 (ec1702_3440_1_4662 I A C n) (ec1702_3440_1_4150 I A C n ec1702_3440_1_101 (ec1702_3440_1_1964 I A C) (ec1702_3440_1_3635 I A C n) (ec1702_3440_1_4521 I A C n))) (ec1702_3440_1_3757 I A C n)) (ec1702_3440_1_6458 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6461 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4466 I A C n) (Nat.add ec1702_3440_1_3603 ec1702_3440_1_3806) (Bool.or Bool.true Bool.false) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_6269 I A C n (ec1702_3440_1_6305 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6462 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4466 I A C n) ec1702_3440_1_4360 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4466 I A C n) (Nat.add ec1702_3440_1_4106 ec1702_3440_1_4360) (Bool.or Bool.true Bool.false) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4471 I A C n ec1702_3440_1_4106 ec1702_3440_1_4360 Bool.true Bool.false (ec1702_3440_1_6461 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6463 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → @LE.le.{0} Real Real.instLE (ec1702_3440_1_3779 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec1702_3440_1_3612 I A C n)) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_538 (ec1702_3440_1_4141 I A C n) (Nat.add ec1702_3440_1_1783 ec1702_3440_1_1331) (ec1702_3440_1_3779 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec1702_3440_1_3612 I A C n)) ec1702_3440_1_1004 (Nat.mul (nat_lit 2) ec1702_3440_1_499) (ec1702_3440_1_4150 I A C n ec1702_3440_1_201 (ec1702_3440_1_3779 I A C n) (ec1702_3440_1_3791 I A C n) (ec1702_3440_1_4147 I A C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec1702_3440_1_4151 I A C n) (ec1702_3440_1_3612 I A C n) ec1702_3440_1_499 (nat_lit 2) (ec1702_3440_1_4148 I A C n (nat_lit 1) (ec1702_3440_1_3612 I A C n) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec1702_3440_1_4628 I A C n))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (ec1702_3440_1_6460 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6466 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4556 I A C n) (Nat.add ec1702_3440_1_3029 ec1702_3440_1_3229) (Bool.or Bool.true Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_6370 I A ec_h0 ec_h2 C n H h (ec1702_3440_1_6225 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6467 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4556 I A C n) (Nat.add ec1702_3440_1_3647 ec1702_3440_1_3623) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_6302 I A C n (ec1702_3440_1_6303 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6469 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4556 I A C n) ec1702_3440_1_4102 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4556 I A C n) (Nat.add ec1702_3440_1_3721 ec1702_3440_1_4102) (Bool.or Bool.true Bool.true) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_4567 I A C n ec1702_3440_1_3721 ec1702_3440_1_4102 Bool.true Bool.true (ec1702_3440_1_6466 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6470 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4556 I A C n) ec1702_3440_1_3889 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4556 I A C n) (Nat.add ec1702_3440_1_4023 ec1702_3440_1_3889) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4567 I A C n ec1702_3440_1_4023 ec1702_3440_1_3889 Bool.false Bool.false (ec1702_3440_1_6467 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6476 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4466 I A C n) (Nat.add ec1702_3440_1_3925 ec1702_3440_1_4115) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_6081 I A C n (ec1702_3440_1_6447 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6477 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4466 I A C n) (Nat.add ec1702_3440_1_3795 ec1702_3440_1_4256) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_6324 I A ec_h0 ec_h2 C n H h (ec1702_3440_1_6394 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6478 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4466 I A C n) ec1702_3440_1_4410 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4466 I A C n) (Nat.add ec1702_3440_1_4394 ec1702_3440_1_4410) (Bool.or Bool.false Bool.true) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_4471 I A C n ec1702_3440_1_4394 ec1702_3440_1_4410 Bool.false Bool.true (ec1702_3440_1_6477 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6482 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4219 I A C n) (Nat.add ec1702_3440_1_4319 ec1702_3440_1_4409) (Bool.or Bool.true Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_6343 I A C n (ec1702_3440_1_6412 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6490 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → @LT.lt.{0} Real Real.instLT (ec1702_3440_1_1165 I A C n) (ec1702_3440_1_2933 I A C n) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_5131 I A C n (ec1702_3440_1_6482 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6491 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec1702_3440_1_2378 I A C n) (ec1702_3440_1_1108 I A C n) → False :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec1702_3440_1_2378 I A C n) (ec1702_3440_1_1108 I A C n)) (ec1702_3440_1_2933 I A C n) (ec1702_3440_1_1165 I A C n) (ec1702_3440_1_169 (nat_lit 3) (nat_lit 0) (ec1702_3440_1_2335 I A C n) (ec1702_3440_1_1108 I A C n) (ec1702_3440_1_4661 I A ec_h0 ec_h2 C n H h)) (ec1702_3440_1_6490 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6492 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → @LT.lt.{0} Real Real.instLT (ec1702_3440_1_1108 I A C n) (ec1702_3440_1_2378 I A C n) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec1702_3440_1_2378 I A C n) (ec1702_3440_1_1108 I A C n) (ec1702_3440_1_6491 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6503 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4556 I A C n) (Nat.add ec1702_3440_1_4108 ec1702_3440_1_4091) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_6418 I A C n (ec1702_3440_1_6438 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6504 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4556 I A C n) (Nat.add ec1702_3440_1_4023 ec1702_3440_1_3889) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_6470 I A C n (ec1702_3440_1_6297 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6506 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4556 I A C n) ec1702_3440_1_4289 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4556 I A C n) (Nat.add ec1702_3440_1_4309 ec1702_3440_1_4289) (Bool.or Bool.false Bool.true) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4567 I A C n ec1702_3440_1_4309 ec1702_3440_1_4289 Bool.false Bool.true (ec1702_3440_1_6504 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6510 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4556 I A C n) (Nat.add ec1702_3440_1_2640 ec1702_3440_1_2744) Bool.true :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_5818 I A C n (ec1702_3440_1_6492 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6511 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4556 I A C n) (Nat.mul (Nat.succ (nat_lit 133738894534394249215)) ec1702_3440_1_3454) Bool.true :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_4562 I A C n ec1702_3440_1_3454 Bool.true (nat_lit 133738894534394249215) (ec1702_3440_1_6510 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6522 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4466 I A C n) (Nat.add ec1702_3440_1_4106 ec1702_3440_1_4360) (Bool.or Bool.true Bool.false) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_6462 I A C n (ec1702_3440_1_6476 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6523 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4466 I A C n) ec1702_3440_1_4570 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4466 I A C n) (Nat.add ec1702_3440_1_4458 ec1702_3440_1_4570) (Bool.or Bool.true Bool.true) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4471 I A C n ec1702_3440_1_4458 ec1702_3440_1_4570 Bool.true Bool.true (ec1702_3440_1_6522 I A C n)

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_ChartCertificate
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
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
@[reducible] noncomputable def ec70422_1919_1_385 :
    Nat :=
  Nat.mul (nat_lit 128) ec70422_1919_1_335

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts
end


