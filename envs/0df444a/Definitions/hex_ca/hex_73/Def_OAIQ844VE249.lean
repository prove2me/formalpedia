-- Prove2me | Definitions.hex_ca.hex_73.Def_OAIQ844VE249
-- name    : OAIQ844VE249
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T19:11:05.480338+00:00
-- url     : https://prove2.me/theorems/ca735dcb-10b9-5c9c-82c0-d326ad510444
-- title:
--   Definitions bundle OAIQ844VE249 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 334 declarations of OpenAI's Lean: 72 definitions and 262 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_1016`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_1019`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_1042`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_1045`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_1071`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_1074`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_1090`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_1092`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_1096`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_1119`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_1122`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_1123`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_1141`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_1173`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_1175`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_1279`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_537`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_587`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_614`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_619`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_644`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_667`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_690`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_705`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_720`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_738`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_754`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_799`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_821`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_822`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_825`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_837`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_879`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_882`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_896`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_907`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_913`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_929`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_935`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_944` and 32 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_ArchimedeanGain`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ArchimedeanGain.lean), [`EffectiveVojta_Jacobian_ChartBound`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ChartBound.lean), [`EffectiveVojta_Jacobian_ChartCertificate`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ChartCertificate.lean), [`EffectiveVojta_Jacobian_LabelLifts`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/LabelLifts.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE231`, `OAIQ844VE232`, `OAIQ844VE233`, `OAIQ844VE234` and `OAIQ844VE235` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE261`, `OAIQ844VE262`, `OAIQ844VE263` and `OAIQ844VE264`.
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
import Definitions.hex_21.hex_55.Def_OAIQ844VE231
import Definitions.hex_3d.hex_9d.Def_OAIQ844VE232
import Definitions.hex_e4.hex_d1.Def_OAIQ844VE233
import Definitions.hex_5f.hex_e2.Def_OAIQ844VE234
import Definitions.hex_a4.hex_6c.Def_OAIQ844VE235

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_ArchimedeanGain
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0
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
theorem ec1702_3440_1_4783 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4168 I A ec_h0 C) ec1702_3440_1_2219 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4168 I A ec_h0 C) (Nat.add ec1702_3440_1_2371 ec1702_3440_1_2219) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec1702_3440_1_4180 I A ec_h0 C ec1702_3440_1_2371 ec1702_3440_1_2219 Bool.false Bool.false (ec1702_3440_1_4183 I A ec_h0 C ec1702_3440_1_2306 Bool.false (nat_lit 1) (ec1702_3440_1_4181 I A ec_h0 C (ec1702_3440_1_1953 I A C) (ec1702_3440_1_1412 I A C) ec1702_3440_1_1266 ec1702_3440_1_1679 (ec1702_3440_1_4178 I A ec_h0 C (nat_lit 1) (ec1702_3440_1_1953 I A C) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 72)) (ec1702_3440_1_4715 I A ec_h0 C)) (ec1702_3440_1_4167 I A ec_h0 C ec1702_3440_1_1015 (ec1702_3440_1_1412 I A C) (ec1702_3440_1_4004 I A ec_h0 C) (ec1702_3440_1_4526 I A ec_h0 C)) (ec1702_3440_1_1455 I A C ec1702_3440_1_466 ec1702_3440_1_306 (ec1702_3440_1_1953 I A C) (ec1702_3440_1_1412 I A C) (ec1702_3440_1_1965 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec1702_3440_1_1856 I A C) (ec1702_3440_1_1412 I A C) (ec1702_3440_1_1856 I A C) (ec1702_3440_1_1443 I A C ec1702_3440_1_306 (ec1702_3440_1_1856 I A C) ec1702_3440_1_306 (ec1702_3440_1_1856 I A C) (ec1702_3440_1_1468 I A C) ec1702_3440_1_395 (ec1702_3440_1_1893 I A C)) (ec1702_3440_1_1468 I A C)) ec1702_3440_1_1416)))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5252 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4162 I A C n) (Nat.add ec1702_3440_1_2256 ec1702_3440_1_2960) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_5112 I A C n (ec1702_3440_1_2338 I A C n (ec1702_3440_1_2208 I A C n (ec1702_3440_1_4510 I A ec_h0 ec_h2 C n H h) (ec1702_3440_1_4509 I A ec_h0 ec_h2 C n H h)))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5269 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4162 I A C n) (Nat.mul (Nat.succ (nat_lit 255)) ec1702_3440_1_3471) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_4174 I A C n ec1702_3440_1_3471 Bool.false (nat_lit 255) (ec1702_3440_1_5252 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5508 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4632 I A ec_h0 C n) (ec1702_3440_1_1037 n) ec1702_3440_1_2643 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4632 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec1702_3440_1_1582 I A C n) (ec1702_3440_1_1037 n)) (Nat.add ec1702_3440_1_2660 ec1702_3440_1_2643) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4642 I A ec_h0 C n (ec1702_3440_1_1582 I A C n) (ec1702_3440_1_1037 n) ec1702_3440_1_2660 ec1702_3440_1_2643 (ec1702_3440_1_5450 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5571 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec1702_3440_1_1412 I A C) (ec1702_3440_1_2562 I ec_h0 n))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec1702_3440_1_1412 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec1702_3440_1_2562 I ec_h0 n))) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ (ec1702_3440_1_1497 I A C (ec1702_3440_1_2562 I ec_h0 n)).2 (ec1702_3440_1_5568 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5633 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4543 I A ec_h0 C n) ec1702_3440_1_167 ec1702_3440_1_2810 → @Eq.{1} Real ec1702_3440_1_167 ec1702_3440_1_1342 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4543 I A ec_h0 C n) (Nat.add ec1702_3440_1_2357 ec1702_3440_1_2810) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4552 I A ec_h0 C n ec1702_3440_1_1342 ec1702_3440_1_167 ec1702_3440_1_2357 ec1702_3440_1_2810 (ec1702_3440_1_5593 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5639 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29033985212416) ec1702_3440_1_1922 (ec1702_3440_1_4536 I A ec_h0 C n)) (ec1702_3440_1_2226 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_1922 ec1702_3440_1_742) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4545 I A ec_h0 C n ec1702_3440_1_742 (ec1702_3440_1_2226 n) (ec1702_3440_1_3674 I ec_h0 n) (ec1702_3440_1_5591 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5660 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4162 I A C n) (Nat.add ec1702_3440_1_3089 ec1702_3440_1_3497) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_4928 I A ec_h0 ec_h2 C n H h (ec1702_3440_1_5269 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5678 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4543 I A ec_h0 C n) (ec1702_3440_1_440 I ec_h0) ec1702_3440_1_2522 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4543 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec1702_3440_1_2226 n) (ec1702_3440_1_440 I ec_h0)) (Nat.add ec1702_3440_1_2295 ec1702_3440_1_2522) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4551 I A ec_h0 C n (ec1702_3440_1_2226 n) (ec1702_3440_1_440 I ec_h0) ec1702_3440_1_2295 ec1702_3440_1_2522 (ec1702_3440_1_5639 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5680 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29033985212416) ec1702_3440_1_1922 (ec1702_3440_1_4536 I A ec_h0 C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec1702_3440_1_165) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_1922 ec1702_3440_1_577) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4542 I A ec_h0 C n ec1702_3440_1_577 ec1702_3440_1_165 (ec1702_3440_1_3611 I ec_h0 n) (ec1702_3440_1_5638 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5713 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4543 I A ec_h0 C n) ec1702_3440_1_1332 ec1702_3440_1_2827 → @Eq.{1} Real ec1702_3440_1_1332 ec1702_3440_1_165 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4543 I A ec_h0 C n) (Nat.add ec1702_3440_1_2257 ec1702_3440_1_2827) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4552 I A ec_h0 C n ec1702_3440_1_165 ec1702_3440_1_1332 ec1702_3440_1_2257 ec1702_3440_1_2827 (ec1702_3440_1_5680 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5714 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29033985212416) ec1702_3440_1_1922 (ec1702_3440_1_4536 I A ec_h0 C n)) (ec1702_3440_1_2644 I ec_h0 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_1922 ec1702_3440_1_340) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4545 I A ec_h0 C n ec1702_3440_1_340 (ec1702_3440_1_2644 I ec_h0 n) (ec1702_3440_1_3072 n) (ec1702_3440_1_5679 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5716 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29033985212416) ec1702_3440_1_1922 (ec1702_3440_1_4536 I A ec_h0 C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec1702_3440_1_2644 I ec_h0 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_1922 ec1702_3440_1_340) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4542 I A ec_h0 C n ec1702_3440_1_340 (ec1702_3440_1_2644 I ec_h0 n) (ec1702_3440_1_3072 n) (ec1702_3440_1_5679 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5747 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29033985212416) ec1702_3440_1_1922 (ec1702_3440_1_4536 I A ec_h0 C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec1702_3440_1_2137 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_1922 ec1702_3440_1_275) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4542 I A ec_h0 C n ec1702_3440_1_275 (ec1702_3440_1_2137 n) (ec1702_3440_1_1860 n) (ec1702_3440_1_5715 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5751 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4543 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec1702_3440_1_2226 n) (ec1702_3440_1_440 I ec_h0)) ec1702_3440_1_3279 → @LE.le.{0} Real Real.instLE (ec1702_3440_1_2644 I ec_h0 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec1702_3440_1_2226 n) (ec1702_3440_1_440 I ec_h0)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4543 I A ec_h0 C n) (Nat.add ec1702_3440_1_2186 ec1702_3440_1_3279) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4546 I A ec_h0 C n (ec1702_3440_1_2644 I ec_h0 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec1702_3440_1_2226 n) (ec1702_3440_1_440 I ec_h0)) ec1702_3440_1_2186 ec1702_3440_1_3279 (ec1702_3440_1_5716 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5778 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29033985212416) ec1702_3440_1_1922 (ec1702_3440_1_4536 I A ec_h0 C n)) (ec1702_3440_1_1315 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_1922 ec1702_3440_1_57) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4545 I A ec_h0 C n ec1702_3440_1_57 (ec1702_3440_1_1315 n) ec1702_3440_1_766 (ec1702_3440_1_5749 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5779 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29033985212416) ec1702_3440_1_1922 (ec1702_3440_1_4536 I A ec_h0 C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec1702_3440_1_1315 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_1922 ec1702_3440_1_57) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4542 I A ec_h0 C n ec1702_3440_1_57 (ec1702_3440_1_1315 n) ec1702_3440_1_766 (ec1702_3440_1_5749 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5787 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4543 I A ec_h0 C n) (ec1702_3440_1_1995 n) ec1702_3440_1_3359 → @Eq.{1} Real (ec1702_3440_1_2137 n) (ec1702_3440_1_1995 n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4543 I A ec_h0 C n) (Nat.add ec1702_3440_1_2096 ec1702_3440_1_3359) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4547 I A ec_h0 C n (ec1702_3440_1_2137 n) (ec1702_3440_1_1995 n) ec1702_3440_1_2096 ec1702_3440_1_3359 (ec1702_3440_1_5747 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5807 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29033985212416) ec1702_3440_1_1922 (ec1702_3440_1_4536 I A ec_h0 C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec1702_3440_1_306) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_1922 (nat_lit 1)) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4542 I A ec_h0 C n (nat_lit 1) ec1702_3440_1_306 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 29033985212416)) (ec1702_3440_1_5780 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5809 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4543 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 524288) (ec1702_3440_1_1315 n))) (Nat.mul (nat_lit 524288) ec1702_3440_1_2069) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4548 I A ec_h0 C n (ec1702_3440_1_1315 n) ec1702_3440_1_2069 (nat_lit 524288) (ec1702_3440_1_5779 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5847 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4543 I A ec_h0 C n) ec1702_3440_1_1342 ec1702_3440_1_2348 → @Eq.{1} Real ec1702_3440_1_1342 ec1702_3440_1_306 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4543 I A ec_h0 C n) (Nat.add ec1702_3440_1_1986 ec1702_3440_1_2348) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4552 I A ec_h0 C n ec1702_3440_1_306 ec1702_3440_1_1342 ec1702_3440_1_1986 ec1702_3440_1_2348 (ec1702_3440_1_5807 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5849 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4543 I A ec_h0 C n) (ec1702_3440_1_1771 n) ec1702_3440_1_2926 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4543 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec1702_3440_1_306 (ec1702_3440_1_1771 n)) (Nat.add ec1702_3440_1_1996 ec1702_3440_1_2926) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4551 I A ec_h0 C n ec1702_3440_1_306 (ec1702_3440_1_1771 n) ec1702_3440_1_1996 ec1702_3440_1_2926 (ec1702_3440_1_5808 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5850 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4543 I A ec_h0 C n) ec1702_3440_1_306 ec1702_3440_1_1996 → @LT.lt.{0} Real Real.instLT (ec1702_3440_1_1404 n) ec1702_3440_1_306 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4543 I A ec_h0 C n) (Nat.add ec1702_3440_1_2090 ec1702_3440_1_1996) Bool.true :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4553 I A ec_h0 C n (ec1702_3440_1_1404 n) ec1702_3440_1_306 ec1702_3440_1_2090 ec1702_3440_1_1996 (ec1702_3440_1_5809 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5871 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec1702_3440_1_306 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4543 I A ec_h0 C n) (Nat.add (nat_lit 0) ec1702_3440_1_1996) Bool.true :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4553 I A ec_h0 C n OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec1702_3440_1_306 (nat_lit 0) ec1702_3440_1_1996 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec1702_3440_1_4543 I A ec_h0 C n)) (ec1702_3440_1_5808 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5872 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4543 I A ec_h0 C n) (Nat.add (nat_lit 0) ec1702_3440_1_1996) Bool.true :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5871 I A ec_h0 C n OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5898 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4543 I A ec_h0 C n) (Nat.mul (Nat.succ (nat_lit 1138165809150)) ec1702_3440_1_2039) Bool.true :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4549 I A ec_h0 C n ec1702_3440_1_2039 Bool.true (nat_lit 1138165809150) (ec1702_3440_1_5872 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5899 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @Eq.{1} Real (ec1702_3440_1_1771 n) (ec1702_3440_1_1315 n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4543 I A ec_h0 C n) (Nat.add ec1702_3440_1_2922 ec1702_3440_1_2071) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4547 I A ec_h0 C n (ec1702_3440_1_1771 n) (ec1702_3440_1_1315 n) ec1702_3440_1_2922 ec1702_3440_1_2071 (ec1702_3440_1_4542 I A ec_h0 C n ec1702_3440_1_1854 (ec1702_3440_1_1771 n) (ec1702_3440_1_4529 I A ec_h0 C n) (ec1702_3440_1_4544 I A ec_h0 C n)) (ec1702_3440_1_5778 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5903 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4543 I A ec_h0 C n) (Nat.add ec1702_3440_1_2922 ec1702_3440_1_2071) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5899 I A ec_h0 C n (ec1702_3440_1_3080 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5925 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4543 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec1702_3440_1_306 (ec1702_3440_1_1771 n)) (Nat.add ec1702_3440_1_1996 ec1702_3440_1_2926) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5849 I A ec_h0 C n (ec1702_3440_1_4545 I A ec_h0 C n ec1702_3440_1_1854 (ec1702_3440_1_1771 n) (ec1702_3440_1_4529 I A ec_h0 C n) (ec1702_3440_1_4544 I A ec_h0 C n))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5929 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @Eq.{1} Real ec1702_3440_1_167 ec1702_3440_1_1342 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4543 I A ec_h0 C n) (Nat.add ec1702_3440_1_2357 ec1702_3440_1_2810) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5633 I A ec_h0 C n (ec1702_3440_1_5016 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5930 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4543 I A ec_h0 C n) (Nat.add ec1702_3440_1_2357 ec1702_3440_1_2810) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5929 I A ec_h0 C n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5931 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4543 I A ec_h0 C n) (Nat.mul (Nat.succ (nat_lit 524287)) ec1702_3440_1_3371) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4549 I A ec_h0 C n ec1702_3440_1_3371 Bool.false (nat_lit 524287) (ec1702_3440_1_5903 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5957 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @Eq.{1} Real ec1702_3440_1_1332 ec1702_3440_1_165 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4543 I A ec_h0 C n) (Nat.add ec1702_3440_1_2257 ec1702_3440_1_2827) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5713 I A ec_h0 C n (ec1702_3440_1_4903 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5959 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4543 I A ec_h0 C n) (Nat.add ec1702_3440_1_2257 ec1702_3440_1_2827) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5957 I A ec_h0 C n ec1702_3440_1_1508

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5964 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4543 I A ec_h0 C n) (Nat.mul (Nat.succ (nat_lit 549755813887)) ec1702_3440_1_3398) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4549 I A ec_h0 C n ec1702_3440_1_3398 Bool.false (nat_lit 549755813887) (ec1702_3440_1_5930 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5968 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4543 I A ec_h0 C n) ec1702_3440_1_3445 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4543 I A ec_h0 C n) (Nat.add ec1702_3440_1_3406 ec1702_3440_1_3445) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4554 I A ec_h0 C n ec1702_3440_1_3406 ec1702_3440_1_3445 Bool.false Bool.false (ec1702_3440_1_5931 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5991 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4543 I A ec_h0 C n) (Nat.mul (Nat.succ (nat_lit 549755813887)) ec1702_3440_1_3376) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4549 I A ec_h0 C n ec1702_3440_1_3376 Bool.false (nat_lit 549755813887) (ec1702_3440_1_5959 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5996 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4543 I A ec_h0 C n) ec1702_3440_1_3400 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4543 I A ec_h0 C n) (Nat.add ec1702_3440_1_3425 ec1702_3440_1_3400) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4554 I A ec_h0 C n ec1702_3440_1_3425 ec1702_3440_1_3400 Bool.false Bool.false (ec1702_3440_1_5964 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6070 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4632 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec1702_3440_1_1582 I A C n) (ec1702_3440_1_1037 n)) (Nat.add ec1702_3440_1_2660 ec1702_3440_1_2643) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5508 I A ec_h0 C n (ec1702_3440_1_5551 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6097 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4543 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec1702_3440_1_2226 n) (ec1702_3440_1_440 I ec_h0)) (Nat.add ec1702_3440_1_2295 ec1702_3440_1_2522) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5678 I A ec_h0 C n (ec1702_3440_1_5495 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6106 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4543 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec1702_3440_1_1494 I A C) (ec1702_3440_1_2644 I ec_h0 n)) (Nat.add ec1702_3440_1_2546 ec1702_3440_1_2179) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5489 I A ec_h0 C n (ec1702_3440_1_5714 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6123 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4162 I A C n) (Nat.add ec1702_3440_1_3832 ec1702_3440_1_3833) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_5601 I A ec_h0 ec_h2 C n H h (ec1702_3440_1_5660 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6187 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4632 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec1702_3440_1_1108 I A C n) (ec1702_3440_1_331 I A C)) (Nat.add ec1702_3440_1_2756 ec1702_3440_1_2104) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5277 I A ec_h0 C n (ec1702_3440_1_6018 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6189 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @Eq.{1} Real ec1702_3440_1_1342 ec1702_3440_1_306 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4543 I A ec_h0 C n) (Nat.add ec1702_3440_1_1986 ec1702_3440_1_2348) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5847 I A ec_h0 C n (ec1702_3440_1_5592 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6190 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4543 I A ec_h0 C n) (Nat.add ec1702_3440_1_1986 ec1702_3440_1_2348) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_6189 I A ec_h0 C n ec1702_3440_1_1706

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6198 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4543 I A ec_h0 C n) (Nat.mul (Nat.succ (nat_lit 1687922147327)) ec1702_3440_1_3142) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4549 I A ec_h0 C n ec1702_3440_1_3142 Bool.false (nat_lit 1687922147327) (ec1702_3440_1_6190 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6210 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4543 I A ec_h0 C n) ec1702_3440_1_3463 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4543 I A ec_h0 C n) (Nat.add ec1702_3440_1_3172 ec1702_3440_1_3463) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4554 I A ec_h0 C n ec1702_3440_1_3172 ec1702_3440_1_3463 Bool.false Bool.false (ec1702_3440_1_6198 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6233 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @LT.lt.{0} Real Real.instLT (ec1702_3440_1_1404 n) ec1702_3440_1_306 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4543 I A ec_h0 C n) (Nat.add ec1702_3440_1_2090 ec1702_3440_1_1996) Bool.true :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5850 I A ec_h0 C n (ec1702_3440_1_5808 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6237 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @LE.le.{0} Real Real.instLE (ec1702_3440_1_3086 I A ec_h0 C n) (ec1702_3440_1_1564 I A C (ec1702_3440_1_2644 I ec_h0 n)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4543 I A ec_h0 C n) (Nat.add ec1702_3440_1_2713 ec1702_3440_1_3264) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5306 I A ec_h0 C n (ec1702_3440_1_6106 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6254 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @Eq.{1} Real (ec1702_3440_1_2137 n) (ec1702_3440_1_1995 n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4543 I A ec_h0 C n) (Nat.add ec1702_3440_1_2096 ec1702_3440_1_3359) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5787 I A ec_h0 C n (ec1702_3440_1_5925 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6255 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4543 I A ec_h0 C n) (Nat.add ec1702_3440_1_2096 ec1702_3440_1_3359) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_6254 I A ec_h0 C n (ec1702_3440_1_1968 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6272 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4543 I A ec_h0 C n) (Nat.mul (Nat.succ (nat_lit 524287)) ec1702_3440_1_3634) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4549 I A ec_h0 C n ec1702_3440_1_3634 Bool.false (nat_lit 524287) (ec1702_3440_1_6255 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6279 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4543 I A ec_h0 C n) ec1702_3440_1_3885 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4543 I A ec_h0 C n) (Nat.add ec1702_3440_1_3646 ec1702_3440_1_3885) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4554 I A ec_h0 C n ec1702_3440_1_3646 ec1702_3440_1_3885 Bool.false Bool.false (ec1702_3440_1_6272 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6299 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @Eq.{1} Real (ec1702_3440_1_2002 I A C n) (ec1702_3440_1_2043 I A C n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4632 I A ec_h0 C n) (Nat.add ec1702_3440_1_2391 ec1702_3440_1_3414) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5820 I A ec_h0 C n (ec1702_3440_1_6070 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6301 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @LE.le.{0} Real Real.instLE (ec1702_3440_1_2644 I ec_h0 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec1702_3440_1_2226 n) (ec1702_3440_1_440 I ec_h0)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4543 I A ec_h0 C n) (Nat.add ec1702_3440_1_2186 ec1702_3440_1_3279) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5751 I A ec_h0 C n (ec1702_3440_1_6097 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6304 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4162 I A C n) (Nat.add ec1702_3440_1_3937 ec1702_3440_1_4190) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_5703 I A C n (ec1702_3440_1_6123 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6306 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4632 I A ec_h0 C n) (Nat.add ec1702_3440_1_2391 ec1702_3440_1_3414) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_6299 I A ec_h0 C n (ec1702_3440_1_4507 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6312 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4543 I A ec_h0 C n) (Nat.add ec1702_3440_1_3406 ec1702_3440_1_3445) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5968 I A ec_h0 C n (ec1702_3440_1_6002 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6314 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @Eq.{1} Real (ec1702_3440_1_1582 I A C n) (ec1702_3440_1_1397 I A C n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4632 I A ec_h0 C n) (Nat.add ec1702_3440_1_2666 ec1702_3440_1_3312) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5511 I A ec_h0 C n (ec1702_3440_1_6187 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6316 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4543 I A ec_h0 C n) (Nat.add ec1702_3440_1_3425 ec1702_3440_1_3400) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5996 I A ec_h0 C n (ec1702_3440_1_5991 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6318 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4632 I A ec_h0 C n) (Nat.add ec1702_3440_1_2666 ec1702_3440_1_3312) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_6314 I A ec_h0 C n (ec1702_3440_1_4422 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6320 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4632 I A ec_h0 C n) (Nat.mul (Nat.succ (nat_lit 39)) ec1702_3440_1_3693) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4640 I A ec_h0 C n ec1702_3440_1_3693 Bool.false (nat_lit 39) (ec1702_3440_1_6306 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6323 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4543 I A ec_h0 C n) ec1702_3440_1_4138 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4543 I A ec_h0 C n) (Nat.add ec1702_3440_1_3888 ec1702_3440_1_4138) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4554 I A ec_h0 C n ec1702_3440_1_3888 ec1702_3440_1_4138 Bool.false Bool.false (ec1702_3440_1_6312 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6325 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4632 I A ec_h0 C n) (Nat.mul (Nat.succ (nat_lit 47)) ec1702_3440_1_3685) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4640 I A ec_h0 C n ec1702_3440_1_3685 Bool.false (nat_lit 47) (ec1702_3440_1_6318 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6328 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4543 I A ec_h0 C n) (Nat.add ec1702_3440_1_2186 ec1702_3440_1_3279) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_6301 I A ec_h0 C n ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.weak_mul_rules Bool.true (ec1702_3440_1_2137 n) (ec1702_3440_1_295 I ec_h0)).2 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken ec1702_3440_1_306 (ec1702_3440_1_2137 n) (ec1702_3440_1_3301 n ec1702_3440_1_2290 ec1702_3440_1_306 (ec1702_3440_1_2137 n) ec1702_3440_1_520 ec1702_3440_1_683 (ec1702_3440_1_4333 n) (ec1702_3440_1_4244 n) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec1702_3440_1_3628 n Bool.true Bool.false (ec1702_3440_1_3325 n (ec1702_3440_1_1771 n) (nat_lit 0) ec1702_3440_1_933 (ec1702_3440_1_3320 n) (ec1702_3440_1_4017 n) (ec1702_3440_1_4535 I A ec_h0 ec_h2 C n H h)) (ec1702_3440_1_4625 n)))))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6331 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4543 I A ec_h0 C n) (Nat.mul (Nat.succ (nat_lit 34359738367)) ec1702_3440_1_3598) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_4549 I A ec_h0 C n ec1702_3440_1_3598 Bool.false (nat_lit 34359738367) (ec1702_3440_1_6328 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6336 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4543 I A ec_h0 C n) ec1702_3440_1_3446 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4543 I A ec_h0 C n) (Nat.add ec1702_3440_1_3619 ec1702_3440_1_3446) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_4554 I A ec_h0 C n ec1702_3440_1_3619 ec1702_3440_1_3446 Bool.false Bool.false (ec1702_3440_1_6331 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6341 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4543 I A ec_h0 C n) (Nat.add ec1702_3440_1_2090 ec1702_3440_1_1996) Bool.true :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_6233 I A ec_h0 C n (ec1702_3440_1_5478 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6348 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @LT.lt.{0} Real Real.instLT (ec1702_3440_1_2378 I A C n) (ec1702_3440_1_1420 I A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4632 I A ec_h0 C n) (Nat.add ec1702_3440_1_2049 ec1702_3440_1_2182) Bool.true :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_6099 I A ec_h0 C n (ec1702_3440_1_5988 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6349 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4543 I A ec_h0 C n) ec1702_3440_1_2135 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4543 I A ec_h0 C n) (Nat.add ec1702_3440_1_3046 ec1702_3440_1_2135) (Bool.or Bool.true Bool.true) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_4554 I A ec_h0 C n ec1702_3440_1_3046 ec1702_3440_1_2135 Bool.true Bool.true (ec1702_3440_1_6341 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6361 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4543 I A ec_h0 C n) (Nat.add ec1702_3440_1_2713 ec1702_3440_1_3264) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_6237 I A ec_h0 C n (ec1702_3440_1_5571 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6365 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4543 I A ec_h0 C n) (Nat.mul (Nat.succ (nat_lit 34359738367)) ec1702_3440_1_3668) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_4549 I A ec_h0 C n ec1702_3440_1_3668 Bool.false (nat_lit 34359738367) (ec1702_3440_1_6361 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6372 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4543 I A ec_h0 C n) ec1702_3440_1_3952 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4543 I A ec_h0 C n) (Nat.add ec1702_3440_1_3680 ec1702_3440_1_3952) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_4554 I A ec_h0 C n ec1702_3440_1_3680 ec1702_3440_1_3952 Bool.false Bool.false (ec1702_3440_1_6365 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6398 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4543 I A ec_h0 C n) (Nat.add ec1702_3440_1_3172 ec1702_3440_1_3463) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_6210 I A ec_h0 C n (ec1702_3440_1_5973 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6436 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4543 I A ec_h0 C n) (Nat.add ec1702_3440_1_3046 ec1702_3440_1_2135) (Bool.or Bool.true Bool.true) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_6349 I A ec_h0 ec_h2 C n H h (ec1702_3440_1_5898 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6441 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4543 I A ec_h0 C n) ec1702_3440_1_3834 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4543 I A ec_h0 C n) (Nat.add ec1702_3440_1_3499 ec1702_3440_1_3834) (Bool.or Bool.true Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_4554 I A ec_h0 C n ec1702_3440_1_3499 ec1702_3440_1_3834 Bool.true Bool.false (ec1702_3440_1_6436 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6446 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4543 I A ec_h0 C n) (Nat.add ec1702_3440_1_3619 ec1702_3440_1_3446) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_6336 I A ec_h0 ec_h2 C n H h (ec1702_3440_1_6013 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6455 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4632 I A ec_h0 C n) (Nat.add ec1702_3440_1_3423 ec1702_3440_1_3692) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_6141 I A ec_h0 C n (ec1702_3440_1_6325 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6457 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4632 I A ec_h0 C n) ec1702_3440_1_4021 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4632 I A ec_h0 C n) (Nat.add ec1702_3440_1_3994 ec1702_3440_1_4021) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4637 I A ec_h0 C n ec1702_3440_1_3994 ec1702_3440_1_4021 Bool.false Bool.false (ec1702_3440_1_6455 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6464 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4543 I A ec_h0 C n) (Nat.add ec1702_3440_1_3646 ec1702_3440_1_3885) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_6279 I A ec_h0 C n (ec1702_3440_1_6316 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6465 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4162 I A C n) (Nat.add ec1702_3440_1_4160 ec1702_3440_1_4393) (Bool.or Bool.true Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_6287 I A C n (ec1702_3440_1_6304 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6473 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → @LT.lt.{0} Real Real.instLT (ec1702_3440_1_2933 I A C n) (ec1702_3440_1_1495 I A C) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_5286 I A C n (ec1702_3440_1_6465 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6474 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → ec1702_3440_1_1440 I A C (ec1702_3440_1_2378 I A C n) → False :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (ec1702_3440_1_1440 I A C (ec1702_3440_1_2378 I A C n)) (ec1702_3440_1_1495 I A C) (ec1702_3440_1_2933 I A C n) (ec1702_3440_1_1652 I A C (ec1702_3440_1_2335 I A C n) (ec1702_3440_1_4511 I A ec_h0 ec_h2 C n H h)) (ec1702_3440_1_6473 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6475 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → @LT.lt.{0} Real Real.instLT (ec1702_3440_1_2378 I A C n) (ec1702_3440_1_1420 I A C) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_1454 I A C (ec1702_3440_1_2378 I A C n) (ec1702_3440_1_6474 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6484 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4632 I A ec_h0 C n) (Nat.add ec1702_3440_1_3569 ec1702_3440_1_3708) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_6432 I A ec_h0 C n (ec1702_3440_1_6320 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6495 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4632 I A ec_h0 C n) (Nat.add ec1702_3440_1_3101 ec1702_3440_1_3551) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_6359 I A ec_h0 ec_h2 C n H h (ec1702_3440_1_6444 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6497 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4543 I A ec_h0 C n) (Nat.add ec1702_3440_1_3680 ec1702_3440_1_3952) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_6372 I A ec_h0 ec_h2 C n H h (ec1702_3440_1_6446 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6499 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4543 I A ec_h0 C n) (Nat.add ec1702_3440_1_3499 ec1702_3440_1_3834) (Bool.or Bool.true Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_6441 I A ec_h0 ec_h2 C n H h (ec1702_3440_1_6398 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6500 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4543 I A ec_h0 C n) ec1702_3440_1_4362 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4543 I A ec_h0 C n) (Nat.add ec1702_3440_1_4090 ec1702_3440_1_4362) (Bool.or Bool.true Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_4554 I A ec_h0 C n ec1702_3440_1_4090 ec1702_3440_1_4362 Bool.true Bool.false (ec1702_3440_1_6499 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6501 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4543 I A ec_h0 C n) (Nat.add ec1702_3440_1_3888 ec1702_3440_1_4138) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_6323 I A ec_h0 C n (ec1702_3440_1_6464 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6502 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4632 I A ec_h0 C n) (Nat.add ec1702_3440_1_3994 ec1702_3440_1_4021) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_6457 I A ec_h0 C n (ec1702_3440_1_6391 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6505 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4632 I A ec_h0 C n) ec1702_3440_1_4286 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4632 I A ec_h0 C n) (Nat.add ec1702_3440_1_4342 ec1702_3440_1_4286) (Bool.or Bool.false Bool.true) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4637 I A ec_h0 C n ec1702_3440_1_4342 ec1702_3440_1_4286 Bool.false Bool.true (ec1702_3440_1_6502 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6509 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4632 I A ec_h0 C n) (Nat.add ec1702_3440_1_3487 ec1702_3440_1_4025) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_6037 I A ec_h0 C n (ec1702_3440_1_6484 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6517 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4632 I A ec_h0 C n) (Nat.add ec1702_3440_1_2049 ec1702_3440_1_2182) Bool.true :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_6348 I A ec_h0 C n (ec1702_3440_1_6475 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6518 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4632 I A ec_h0 C n) (Nat.mul (Nat.succ (nat_lit 16)) ec1702_3440_1_3084) Bool.true :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_4640 I A ec_h0 C n ec1702_3440_1_3084 Bool.true (nat_lit 16) (ec1702_3440_1_6517 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6519 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4632 I A ec_h0 C n) ec1702_3440_1_3835 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4632 I A ec_h0 C n) (Nat.add ec1702_3440_1_3128 ec1702_3440_1_3835) (Bool.or Bool.true Bool.true) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_4637 I A ec_h0 C n ec1702_3440_1_3128 ec1702_3440_1_3835 Bool.true Bool.true (ec1702_3440_1_6518 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6533 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4632 I A ec_h0 C n) (Nat.add ec1702_3440_1_4038 ec1702_3440_1_4198) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_6489 I A ec_h0 C n (ec1702_3440_1_6509 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6534 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4543 I A ec_h0 C n) (Nat.add ec1702_3440_1_4090 ec1702_3440_1_4362) (Bool.or Bool.true Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_6500 I A ec_h0 ec_h2 C n H h (ec1702_3440_1_6501 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6535 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4543 I A ec_h0 C n) ec1702_3440_1_4572 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4543 I A ec_h0 C n) (Nat.add ec1702_3440_1_4456 ec1702_3440_1_4572) (Bool.or Bool.true Bool.true) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_4554 I A ec_h0 C n ec1702_3440_1_4456 ec1702_3440_1_4572 Bool.true Bool.true (ec1702_3440_1_6534 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6678 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → Not (ec1702_3440_1_18 (ec1702_3440_1_3956 I A ec_h0 C n) (ec1702_3440_1_1420 I A C)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) (ec1702_3440_1_3842 I A ec_h0 C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 1) (ec1702_3440_1_2961 I A ec_h0 C)) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) (h_1 : Not (ec1702_3440_1_18 (ec1702_3440_1_3956 I A ec_h0 C n) (ec1702_3440_1_1420 I A C))) ↦ ec1702_3440_1_5857 I A ec_h0 ec_h2 C n H h (ec1702_3440_1_6127 I A ec_h0 C n (ec1702_3440_1_6640 I A ec_h0 C n ec1702_3440_1_4508 ec1702_3440_1_4512 Bool.true Bool.true (ec1702_3440_1_6640 I A ec_h0 C n ec1702_3440_1_4111 ec1702_3440_1_4414 Bool.true Bool.false (ec1702_3440_1_6640 I A ec_h0 C n ec1702_3440_1_3553 ec1702_3440_1_3866 Bool.true Bool.false (ec1702_3440_1_6640 I A ec_h0 C n ec1702_3440_1_3200 ec1702_3440_1_2080 Bool.true Bool.true (ec1702_3440_1_6614 I A ec_h0 C n ec1702_3440_1_3161 Bool.true (nat_lit 22) (ec1702_3440_1_6313 I A ec_h0 C n (ec1702_3440_1_6671 I A ec_h0 C n h_1))) (ec1702_3440_1_6134 I A ec_h0 C n)) (ec1702_3440_1_6495 I A ec_h0 ec_h2 C n H h)) (ec1702_3440_1_6533 I A ec_h0 C n)) (ec1702_3440_1_6505 I A ec_h0 C n (ec1702_3440_1_6486 I A ec_h0 ec_h2 C n H h (ec1702_3440_1_6519 I A ec_h0 ec_h2 C n H h (ec1702_3440_1_6640 I A ec_h0 C n ec1702_3440_1_3167 ec1702_3440_1_3459 Bool.true Bool.true (ec1702_3440_1_6614 I A ec_h0 C n ec1702_3440_1_3133 Bool.true (nat_lit 27) (ec1702_3440_1_6330 I A ec_h0 C n (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec1702_3440_1_6642 I A ec_h0 C n) ec1702_3440_1_420 (ec1702_3440_1_5860 I A ec_h0 ec_h2 C n H h (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 16692) ec1702_3440_1_584 (ec1702_3440_1_3960 I A ec_h0 C n) (Nat.add ec1702_3440_1_2250 ec1702_3440_1_2279) ec1702_3440_1_1715 (ec1702_3440_1_6633 I A ec_h0 C n) (Nat.add ec1702_3440_1_953 ec1702_3440_1_1191) (ec1702_3440_1_650 ec1702_3440_1_334) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec1702_3440_1_6632 I A ec_h0 C n) ec1702_3440_1_493 ec1702_3440_1_1364 ec1702_3440_1_953 ec1702_3440_1_1191 (ec1702_3440_1_6620 I A ec_h0 C n ec1702_3440_1_8 ec1702_3440_1_493 ec1702_3440_1_768 (ec1702_3440_1_6662 I A ec_h0 C n)) (ec1702_3440_1_6603 I A ec_h0 C n ec1702_3440_1_1342 ec1702_3440_1_1125 (nat_lit 64) (ec1702_3440_1_6620 I A ec_h0 C n ec1702_3440_1_243 ec1702_3440_1_1342 ec1702_3440_1_1413 (ec1702_3440_1_6631 I A ec_h0 C n)))) (ec1702_3440_1_6608 I A ec_h0 C n ec1702_3440_1_334 (ec1702_3440_1_6633 I A ec_h0 C n) ec1702_3440_1_2324 (ec1702_3440_1_6629 I A ec_h0 C n)) (nat_lit 31) (@Eq.refl.{1} Bool Bool.true) (ec1702_3440_1_6604 I A ec_h0 C n ec1702_3440_1_2250 ec1702_3440_1_2279 Bool.false Bool.true (ec1702_3440_1_6604 I A ec_h0 C n ec1702_3440_1_1226 ec1702_3440_1_1626 Bool.false Bool.false (ec1702_3440_1_6644 I A ec_h0 C n ec1702_3440_1_1105 Bool.false (nat_lit 31) (ec1702_3440_1_6639 I A ec_h0 C n ec1702_3440_1_493 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec1702_3440_1_955 (nat_lit 0) (ec1702_3440_1_6608 I A ec_h0 C n ec1702_3440_1_8 ec1702_3440_1_493 ec1702_3440_1_768 (ec1702_3440_1_6662 I A ec_h0 C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec1702_3440_1_6632 I A ec_h0 C n)) ec1702_3440_1_870)) (ec1702_3440_1_6644 I A ec_h0 C n ec1702_3440_1_1534 Bool.false (nat_lit 2047) (ec1702_3440_1_6639 I A ec_h0 C n ec1702_3440_1_1342 ec1702_3440_1_306 ec1702_3440_1_1082 ec1702_3440_1_712 (ec1702_3440_1_6608 I A ec_h0 C n ec1702_3440_1_243 ec1702_3440_1_1342 ec1702_3440_1_1413 (ec1702_3440_1_6631 I A ec_h0 C n)) (ec1702_3440_1_6606 I A ec_h0 C n) ec1702_3440_1_2585))) (ec1702_3440_1_6604 I A ec_h0 C n ec1702_3440_1_1724 ec1702_3440_1_1150 Bool.true Bool.true (ec1702_3440_1_6612 I A ec_h0 C n ec1702_3440_1_491 (ec1702_3440_1_6623 I A ec_h0 C n) ec1702_3440_1_986 ec1702_3440_1_1257 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec1702_3440_1_6632 I A ec_h0 C n) ec1702_3440_1_306 ec1702_3440_1_770 (nat_lit 2061) (ec1702_3440_1_6608 I A ec_h0 C n (nat_lit 1) ec1702_3440_1_306 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16692)) (ec1702_3440_1_4575 I A ec_h0 C n))) (ec1702_3440_1_6603 I A ec_h0 C n (ec1702_3440_1_6633 I A ec_h0 C n) ec1702_3440_1_1173 (nat_lit 32) (ec1702_3440_1_6620 I A ec_h0 C n ec1702_3440_1_334 (ec1702_3440_1_6633 I A ec_h0 C n) ec1702_3440_1_2324 (ec1702_3440_1_6629 I A ec_h0 C n))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 8756) ec1702_3440_1_619 (ec1702_3440_1_4293 I A ec_h0 C n) (Nat.add ec1702_3440_1_1580 ec1702_3440_1_3003) ec1702_3440_1_491 (ec1702_3440_1_6623 I A ec_h0 C n) (Nat.mul (nat_lit 2061) ec1702_3440_1_808) (Nat.mul (nat_lit 32) ec1702_3440_1_1222) (ec1702_3440_1_6656 I A ec_h0 C n ec1702_3440_1_306 ec1702_3440_1_808 (nat_lit 2061) (ec1702_3440_1_6654 I A ec_h0 C n)) (ec1702_3440_1_6661 I A ec_h0 C n (ec1702_3440_1_6633 I A ec_h0 C n) ec1702_3440_1_1222 (nat_lit 32) (ec1702_3440_1_6664 I A ec_h0 C n ec1702_3440_1_321 (ec1702_3440_1_6633 I A ec_h0 C n) (ec1702_3440_1_4015 I A ec_h0 C n) (ec1702_3440_1_4302 I A ec_h0 C n))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec1702_3440_1_6619 I A ec_h0 C n ec1702_3440_1_1580 ec1702_3440_1_3003 Bool.false Bool.true (ec1702_3440_1_6663 I A ec_h0 C n ec1702_3440_1_1448 Bool.false (nat_lit 31) (ec1702_3440_1_4307 I A ec_h0 C n ec1702_3440_1_1342 ec1702_3440_1_306 ec1702_3440_1_1009 ec1702_3440_1_808 (ec1702_3440_1_6664 I A ec_h0 C n ec1702_3440_1_61 ec1702_3440_1_1342 ec1702_3440_1_732 (ec1702_3440_1_4664 I A ec_h0 C n)) (ec1702_3440_1_6654 I A ec_h0 C n) ec1702_3440_1_2585)) (ec1702_3440_1_6619 I A ec_h0 C n ec1702_3440_1_1673 ec1702_3440_1_2330 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec1702_3440_1_4300 I A ec_h0 C n) ec1702_3440_1_475 (ec1702_3440_1_6650 I A ec_h0 C n) ec1702_3440_1_999 ec1702_3440_1_1166 (ec1702_3440_1_6661 I A ec_h0 C n ec1702_3440_1_306 ec1702_3440_1_779 (nat_lit 2093) (ec1702_3440_1_6664 I A ec_h0 C n (nat_lit 1) ec1702_3440_1_306 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8756)) (ec1702_3440_1_4679 I A ec_h0 C n))) (ec1702_3440_1_6656 I A ec_h0 C n (ec1702_3440_1_6607 I A ec_h0 C n) ec1702_3440_1_1098 (nat_lit 32) (ec1702_3440_1_4298 I A ec_h0 C n ec1702_3440_1_278 (ec1702_3440_1_6607 I A ec_h0 C n) ec1702_3440_1_1867 (ec1702_3440_1_4601 I A ec_h0 C n))) (ec1702_3440_1_6676 I A ec_h0 ec_h2 C n H h h_1)) (ec1702_3440_1_6663 I A ec_h0 C n ec1702_3440_1_2266 Bool.false (nat_lit 31) (ec1702_3440_1_4800 I A ec_h0 C n (ec1702_3440_1_6677 I A ec_h0 ec_h2 C n H h h_1))))))) (ec1702_3440_1_6644 I A ec_h0 C n ec1702_3440_1_904 Bool.true (nat_lit 12) (ec1702_3440_1_6612 I A ec_h0 C n OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec1702_3440_1_306 (nat_lit 0) ec1702_3440_1_712 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec1702_3440_1_6632 I A ec_h0 C n)) (ec1702_3440_1_6606 I A ec_h0 C n) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))))))))) (ec1702_3440_1_6614 I A ec_h0 C n ec1702_3440_1_3442 Bool.true (nat_lit 16) (ec1702_3440_1_6059 I A ec_h0 C n (ec1702_3440_1_6666 I A ec_h0 C n (ec1702_3440_1_6638 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (ec1702_3440_1_6613 I A ec_h0 C n (ec1702_3440_1_6638 I A ec_h0 C n)) (ec1702_3440_1_6607 I A ec_h0 C n) (ec1702_3440_1_3342 I A ec_h0 C n) (ec1702_3440_1_296 (ec1702_3440_1_6624 I A ec_h0 C n) (ec1702_3440_1_3075 I A ec_h0 C n) (ec1702_3440_1_6674 I A ec_h0 ec_h2 C n H h h_1)) (ec1702_3440_1_6138 I A ec_h0 C n (ec1702_3440_1_6535 I A ec_h0 ec_h2 C n H h (ec1702_3440_1_6659 I A ec_h0 C n ec1702_3440_1_4390 ec1702_3440_1_4416 Bool.true Bool.true (ec1702_3440_1_6434 I A ec_h0 C n (ec1702_3440_1_5725 I A ec_h0 ec_h2 C n H h (ec1702_3440_1_5882 I A ec_h0 ec_h2 C n H h (ec1702_3440_1_6641 I A ec_h0 C n ec1702_3440_1_3501 Bool.true (nat_lit 34359738367) (ec1702_3440_1_5704 I A ec_h0 C n (ec1702_3440_1_6672 I A ec_h0 ec_h2 C n H h h_1)))))) (ec1702_3440_1_6659 I A ec_h0 C n ec1702_3440_1_4072 ec1702_3440_1_4196 Bool.true Bool.false (ec1702_3440_1_6399 I A ec_h0 C n (ec1702_3440_1_6641 I A ec_h0 C n ec1702_3440_1_3778 Bool.false (nat_lit 34359738367) (ec1702_3440_1_6038 I A ec_h0 C n (ec1702_3440_1_6675 I A ec_h0 ec_h2 C n H h h_1)))) (ec1702_3440_1_6497 I A ec_h0 ec_h2 C n H h)))))))))))))))

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_ChartCertificate
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderZ _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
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
@[reducible] noncomputable def ec70422_1646_1_537 :
    Nat :=
  ec70422_1646_1_500 ec70422_1646_1_19

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_587 :
    Nat :=
  ec70422_1646_1_500 ec70422_1646_1_49

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_614 :
    Nat :=
  ec70422_1646_1_500 ec70422_1646_1_120

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_619 :
    Nat :=
  ec70422_1646_1_500 ec70422_1646_1_155

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_644 :
    Nat :=
  ec70422_1646_1_500 ec70422_1646_1_250

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_667 :
    Nat :=
  ec70422_1646_1_500 ec70422_1646_1_273

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_690 :
    Nat :=
  ec70422_1646_1_500 ec70422_1646_1_305

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_705 :
    Nat :=
  ec70422_1646_1_500 ec70422_1646_1_338

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_720 :
    Nat :=
  ec70422_1646_1_500 ec70422_1646_1_345

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_738 :
    Nat :=
  ec70422_1646_1_500 ec70422_1646_1_379

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_754 :
    Nat :=
  ec70422_1646_1_500 ec70422_1646_1_406

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_799 :
    Nat :=
  ec70422_1646_1_500 ec70422_1646_1_430

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_821 :
    Nat :=
  ec70422_1646_1_500 ec70422_1646_1_436

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_822 :
    Nat :=
  Nat.mul (nat_lit 65536) ec70422_1646_1_799

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_825 :
    Nat :=
  ec70422_1646_1_500 ec70422_1646_1_462

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_837 :
    Nat :=
  Nat.mul (nat_lit 64) ec70422_1646_1_821

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_879 :
    Nat :=
  Nat.add ec70422_1646_1_587 ec70422_1646_1_614

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_882 :
    Nat :=
  ec70422_1646_1_39 ec70422_1646_1_879

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_896 :
    Nat :=
  Nat.add ec70422_1646_1_644 ec70422_1646_1_609

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_907 :
    Nat :=
  ec70422_1646_1_39 ec70422_1646_1_896

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_913 :
    Nat :=
  Nat.add ec70422_1646_1_667 ec70422_1646_1_639

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_929 :
    Nat :=
  ec70422_1646_1_39 ec70422_1646_1_913

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_935 :
    Nat :=
  Nat.add ec70422_1646_1_754 ec70422_1646_1_584

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_944 :
    Nat :=
  Nat.add ec70422_1646_1_619 ec70422_1646_1_719

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_951 :
    Nat :=
  ec70422_1646_1_39 ec70422_1646_1_935

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_953 :
    Nat :=
  ec70422_1646_1_39 ec70422_1646_1_944

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_956 :
    Nat :=
  Nat.add ec70422_1646_1_537 ec70422_1646_1_834

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_957 :
    Nat :=
  Nat.add ec70422_1646_1_690 ec70422_1646_1_711

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_960 :
    Nat :=
  ec70422_1646_1_39 ec70422_1646_1_956

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_962 :
    Nat :=
  ec70422_1646_1_39 ec70422_1646_1_957

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_969 :
    Nat :=
  Nat.add ec70422_1646_1_738 ec70422_1646_1_683

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_974 :
    Nat :=
  Nat.add ec70422_1646_1_825 ec70422_1646_1_622

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_978 :
    Nat :=
  ec70422_1646_1_39 ec70422_1646_1_969

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_983 :
    Nat :=
  ec70422_1646_1_39 ec70422_1646_1_974

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_1016 :
    Nat :=
  Nat.add ec70422_1646_1_837 ec70422_1646_1_796

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_1019 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 196607)) ec70422_1646_1_1016

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_1042 :
    Nat :=
  Nat.add ec70422_1646_1_822 ec70422_1646_1_891

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_1045 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2)) ec70422_1646_1_1042

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_1071 :
    Nat :=
  Nat.add ec70422_1646_1_720 ec70422_1646_1_995

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_1074 :
    Nat :=
  ec70422_1646_1_39 ec70422_1646_1_1071

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_1090 :
    Nat :=
  Nat.add ec70422_1646_1_960 ec70422_1646_1_882

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_1092 :
    Nat :=
  Nat.add ec70422_1646_1_929 ec70422_1646_1_962

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_1096 :
    Nat :=
  Nat.add ec70422_1646_1_961 ec70422_1646_1_951

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_1119 :
    Nat :=
  Nat.add ec70422_1646_1_983 ec70422_1646_1_1019

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_1122 :
    Nat :=
  Nat.add ec70422_1646_1_907 ec70422_1646_1_1045

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_1123 :
    Nat :=
  Nat.add ec70422_1646_1_589 ec70422_1646_1_1092

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_1141 :
    Nat :=
  Nat.add ec70422_1646_1_1074 ec70422_1646_1_978

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_1173 :
    Nat :=
  Nat.add ec70422_1646_1_1090 ec70422_1646_1_1122

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_1175 :
    Nat :=
  Nat.add ec70422_1646_1_1119 ec70422_1646_1_1096

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_1279 :
    Nat :=
  Nat.add ec70422_1646_1_1123 ec70422_1646_1_1175

omit [Fintype I] in
theorem ec70422_1646_1_1290 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec70422_1646_1_346) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false n) :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec70422_1646_1_346 n hn ec70422_1646_1_1288

omit [Fintype I] in
theorem ec70422_1646_1_1291 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) n ec70422_1646_1_73) :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ (ec70422_1646_1_256 n).1 (ec70422_1646_1_1289 n hn)

omit [Fintype I] in
theorem ec70422_1646_1_1292 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec70422_1646_1_340 n))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec70422_1646_1_344 n))) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec70422_1646_1_340 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) (ec70422_1646_1_344 n)) :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ ec70422_1646_1_91 (ec70422_1646_1_340 n) (ec70422_1646_1_344 n) (ec70422_1646_1_1291 n hn)

omit [Fintype I] in
theorem ec70422_1646_1_1339 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1111 n) ec70422_1646_1_917 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1111 n) (Nat.add ec70422_1646_1_824 ec70422_1646_1_917) (Bool.or Bool.false Bool.false) :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ ec70422_1646_1_1114 n ec70422_1646_1_824 ec70422_1646_1_917 Bool.false Bool.false (ec70422_1646_1_1115 n ec70422_1646_1_803 Bool.false (nat_lit 89599) (ec70422_1646_1_1117 n ec70422_1646_1_390 (ec70422_1646_1_12 n) ec70422_1646_1_468 ec70422_1646_1_437 (ec70422_1646_1_1108 n ec70422_1646_1_179 ec70422_1646_1_390 (ec70422_1646_1_875 n) (ec70422_1646_1_1301 n)) (ec70422_1646_1_1306 n) (ec70422_1646_1_1290 n hn)))

omit [Fintype I] in
theorem ec70422_1646_1_1421 :
    ∀ (n K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1646_1_1245 n K) (ec70422_1646_1_795 n K) ec70422_1646_1_719 → @LT.lt.{0} Real Real.instLT (ec70422_1646_1_559 n) (ec70422_1646_1_795 n K) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1245 n K) (Nat.add ec70422_1646_1_619 ec70422_1646_1_719) Bool.true :=
  fun (n K : Real) ↦ ec70422_1646_1_1251 n K (ec70422_1646_1_559 n) (ec70422_1646_1_795 n K) ec70422_1646_1_619 ec70422_1646_1_719 (ec70422_1646_1_1391 n K)

omit [Fintype I] in
theorem ec70422_1646_1_1436 :
    ∀ (n K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45642365268) ec70422_1646_1_512 (ec70422_1646_1_1214 n K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec70422_1646_1_390) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1646_1_512 ec70422_1646_1_50) :=
  fun (n K : Real) ↦ ec70422_1646_1_1230 n K ec70422_1646_1_50 ec70422_1646_1_390 (ec70422_1646_1_362 K) (ec70422_1646_1_1415 n K)

omit [Fintype I] in
theorem ec70422_1646_1_1445 :
    ∀ (n K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1646_1_1233 n K) ec70422_1646_1_46 ec70422_1646_1_703 → @Eq.{1} Real ec70422_1646_1_46 ec70422_1646_1_388 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1233 n K) (Nat.add ec70422_1646_1_624 ec70422_1646_1_703) Bool.false :=
  fun (n K : Real) ↦ ec70422_1646_1_1236 n K ec70422_1646_1_388 ec70422_1646_1_46 ec70422_1646_1_624 ec70422_1646_1_703 (ec70422_1646_1_1416 n K)

omit [Fintype I] in
theorem ec70422_1646_1_1457 :
    ∀ (n K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45642365268) ec70422_1646_1_512 (ec70422_1646_1_1214 n K)) (ec70422_1646_1_23 K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1646_1_512 ec70422_1646_1_5) :=
  fun (n K : Real) ↦ ec70422_1646_1_1234 n K ec70422_1646_1_5 (ec70422_1646_1_23 K) ec70422_1646_1_211 (ec70422_1646_1_1437 n K)

omit [Fintype I] in
theorem ec70422_1646_1_1465 :
    ∀ (n K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1646_1_1233 n K) (ec70422_1646_1_12 n) ec70422_1646_1_817 → @LE.le.{0} Real Real.instLE ec70422_1646_1_390 (ec70422_1646_1_12 n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1233 n K) (Nat.add ec70422_1646_1_601 ec70422_1646_1_817) Bool.false :=
  fun (n K : Real) ↦ ec70422_1646_1_1238 n K ec70422_1646_1_390 (ec70422_1646_1_12 n) ec70422_1646_1_601 ec70422_1646_1_817 (ec70422_1646_1_1436 n K)

omit [Fintype I] in
theorem ec70422_1646_1_1467 :
    ∀ (n K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1646_1_1233 n K) ec70422_1646_1_94 ec70422_1646_1_742 → @LE.le.{0} Real Real.instLE ec70422_1646_1_413 ec70422_1646_1_94 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1233 n K) (Nat.add ec70422_1646_1_640 ec70422_1646_1_742) Bool.false :=
  fun (n K : Real) ↦ ec70422_1646_1_1238 n K ec70422_1646_1_413 ec70422_1646_1_94 ec70422_1646_1_640 ec70422_1646_1_742 (ec70422_1646_1_1440 n K)

omit [Fintype I] in
theorem ec70422_1646_1_1492 :
    ∀ (n K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1646_1_1233 n K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec70422_1646_1_89) (Nat.mul (nat_lit 1048576) ec70422_1646_1_532) :=
  fun (n K : Real) ↦ ec70422_1646_1_1242 n K ec70422_1646_1_89 ec70422_1646_1_532 (nat_lit 1048576) (ec70422_1646_1_1475 n K)

omit [Fintype I] in
theorem ec70422_1646_1_1502 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_776 n) (Nat.add ec70422_1646_1_435 ec70422_1646_1_447) (Bool.or Bool.true Bool.false) :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ ec70422_1646_1_1455 n (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec70422_1646_1_776 n) ec70422_1646_1_416 Bool.false (nat_lit 511) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec70422_1646_1_776 n) ec70422_1646_1_390 (ec70422_1646_1_12 n) ec70422_1646_1_291 ec70422_1646_1_252 (ec70422_1646_1_778 n ec70422_1646_1_77 ec70422_1646_1_390 (ec70422_1646_1_361 n) (ec70422_1646_1_767 n)) (ec70422_1646_1_772 n ec70422_1646_1_22 (ec70422_1646_1_12 n) ec70422_1646_1_235 (ec70422_1646_1_1060 n)) (ec70422_1646_1_1290 n hn)))

omit [Fintype I] in
theorem ec70422_1646_1_1533 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → @LT.lt.{0} Real Real.instLT ec70422_1646_1_136 (ec70422_1646_1_60 n) :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ ec70422_1646_1_154 (ec70422_1646_1_689 n) ec70422_1646_1_774 ec70422_1646_1_136 (ec70422_1646_1_60 n) ec70422_1646_1_249 ec70422_1646_1_303 (ec70422_1646_1_788 n ec70422_1646_1_89 ec70422_1646_1_177 (nat_lit 1173) (ec70422_1646_1_772 n (nat_lit 1) ec70422_1646_1_89 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8788)) (ec70422_1646_1_1120 n))) (ec70422_1646_1_802 n (ec70422_1646_1_12 n) ec70422_1646_1_251 (nat_lit 512) (ec70422_1646_1_778 n ec70422_1646_1_22 (ec70422_1646_1_12 n) ec70422_1646_1_235 (ec70422_1646_1_1060 n))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec70422_1646_1_1502 n hn)

omit [Fintype I] in
theorem ec70422_1646_1_1536 :
    ∀ (n K : Real), @LE.le.{0} Real Real.instLE (ec70422_1646_1_519 n) (ec70422_1646_1_380 n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1245 n K) (Nat.add ec70422_1646_1_738 ec70422_1646_1_683) Bool.false :=
  fun (n K : Real) ↦ ec70422_1646_1_1258 n K (ec70422_1646_1_519 n) (ec70422_1646_1_380 n) ec70422_1646_1_738 ec70422_1646_1_683 (ec70422_1646_1_1249 n K ec70422_1646_1_379 (ec70422_1646_1_519 n) (ec70422_1646_1_1157 n K) (ec70422_1646_1_1326 n K)) (ec70422_1646_1_1248 n K ec70422_1646_1_305 (ec70422_1646_1_380 n) (ec70422_1646_1_1084 n K) (ec70422_1646_1_1349 n K))

omit [Fintype I] in
theorem ec70422_1646_1_1548 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_761 n) (Nat.add ec70422_1646_1_218 ec70422_1646_1_314) Bool.true :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec70422_1646_1_761 n) ec70422_1646_1_136 (ec70422_1646_1_60 n) ec70422_1646_1_218 ec70422_1646_1_314 (ec70422_1646_1_771 n ec70422_1646_1_89 ec70422_1646_1_187 (nat_lit 1173) (ec70422_1646_1_765 n (nat_lit 1) ec70422_1646_1_89 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 433408)) (ec70422_1646_1_1127 n))) (ec70422_1646_1_769 n (ec70422_1646_1_12 n) ec70422_1646_1_269 (nat_lit 512) (ec70422_1646_1_762 n ec70422_1646_1_51 (ec70422_1646_1_12 n) (ec70422_1646_1_555 n) (ec70422_1646_1_753 n))) (ec70422_1646_1_1533 n hn)

omit [Fintype I] in
theorem ec70422_1646_1_1550 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_761 n) (Nat.mul (Nat.succ (nat_lit 63)) ec70422_1646_1_443) Bool.true :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ ec70422_1646_1_766 n ec70422_1646_1_443 Bool.true (nat_lit 63) (ec70422_1646_1_1548 n hn)

omit [Fintype I] in
theorem ec70422_1646_1_1555 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_761 n) ec70422_1646_1_471 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_761 n) (Nat.add ec70422_1646_1_473 ec70422_1646_1_471) (Bool.or Bool.true Bool.false) :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec70422_1646_1_761 n) ec70422_1646_1_473 ec70422_1646_1_471 Bool.true Bool.false (ec70422_1646_1_1550 n hn)

omit [Fintype I] in
theorem ec70422_1646_1_1567 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_761 n) (Nat.add ec70422_1646_1_473 ec70422_1646_1_471) (Bool.or Bool.true Bool.false) :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ ec70422_1646_1_1555 n hn (ec70422_1646_1_766 n ec70422_1646_1_438 Bool.false (nat_lit 511) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec70422_1646_1_761 n) (ec70422_1646_1_76 n) (ec70422_1646_1_375 n) ec70422_1646_1_319 ec70422_1646_1_227 (ec70422_1646_1_771 n (ec70422_1646_1_12 n) ec70422_1646_1_268 (nat_lit 64) (ec70422_1646_1_765 n ec70422_1646_1_51 (ec70422_1646_1_12 n) (ec70422_1646_1_555 n) (ec70422_1646_1_753 n))) (ec70422_1646_1_762 n ec70422_1646_1_27 (ec70422_1646_1_375 n) ec70422_1646_1_239 (ec70422_1646_1_1057 n)) (ec70422_1646_1_263 n)))

omit [Fintype I] in
theorem ec70422_1646_1_1578 :
    ∀ (n K : Real), @LE.le.{0} Real Real.instLE ec70422_1646_1_390 (ec70422_1646_1_12 n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1233 n K) (Nat.add ec70422_1646_1_601 ec70422_1646_1_817) Bool.false :=
  fun (n K : Real) ↦ ec70422_1646_1_1465 n K (ec70422_1646_1_1324 n K)

omit [Fintype I] in
theorem ec70422_1646_1_1584 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → @LT.lt.{0} Real Real.instLT ec70422_1646_1_136 (ec70422_1646_1_393 n) :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 433408) ec70422_1646_1_108 (ec70422_1646_1_675 n) (Nat.add ec70422_1646_1_473 ec70422_1646_1_471) ec70422_1646_1_136 (ec70422_1646_1_393 n) (Nat.mul (nat_lit 1173) ec70422_1646_1_165) (Nat.mul (nat_lit 8) ec70422_1646_1_245) (ec70422_1646_1_769 n ec70422_1646_1_89 ec70422_1646_1_165 (nat_lit 1173) (ec70422_1646_1_762 n (nat_lit 1) ec70422_1646_1_89 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 433408)) (ec70422_1646_1_1127 n))) (ec70422_1646_1_771 n (ec70422_1646_1_375 n) ec70422_1646_1_245 (nat_lit 8) (ec70422_1646_1_765 n ec70422_1646_1_27 (ec70422_1646_1_375 n) ec70422_1646_1_239 (ec70422_1646_1_1057 n))) (nat_lit 63) (@Eq.refl.{1} Bool Bool.true) (ec70422_1646_1_1567 n hn)

omit [Fintype I] in
theorem ec70422_1646_1_1596 :
    ∀ (n K : Real), @LT.lt.{0} Real Real.instLT (ec70422_1646_1_559 n) (ec70422_1646_1_795 n K) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1245 n K) (Nat.add ec70422_1646_1_619 ec70422_1646_1_719) Bool.true :=
  fun (n K : Real) ↦ ec70422_1646_1_1421 n K (ec70422_1646_1_1248 n K ec70422_1646_1_345 (ec70422_1646_1_795 n K) (ec70422_1646_1_1131 n K) (ec70422_1646_1_1333 n K))

omit [Fintype I] in
theorem ec70422_1646_1_1598 :
    ∀ (n K : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1233 n K) (Nat.add ec70422_1646_1_601 ec70422_1646_1_817) Bool.false :=
  fun (n K : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ ec70422_1646_1_1578 n K (ec70422_1646_1_1290 n hn)

omit [Fintype I] in
theorem ec70422_1646_1_1605 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_926 n) (Nat.add ec70422_1646_1_271 ec70422_1646_1_350) Bool.true :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ ec70422_1646_1_940 n ec70422_1646_1_136 (ec70422_1646_1_393 n) ec70422_1646_1_271 ec70422_1646_1_350 (ec70422_1646_1_939 n ec70422_1646_1_89 ec70422_1646_1_222 (nat_lit 1173) (ec70422_1646_1_925 n (nat_lit 1) ec70422_1646_1_89 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 68040)) (ec70422_1646_1_1213 n))) (ec70422_1646_1_937 n (ec70422_1646_1_375 n) ec70422_1646_1_325 (nat_lit 8) (ec70422_1646_1_928 n ec70422_1646_1_101 (ec70422_1646_1_375 n) ec70422_1646_1_730 (ec70422_1646_1_933 n))) (ec70422_1646_1_1584 n hn)

omit [Fintype I] in
theorem ec70422_1646_1_1606 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_926 n) (Nat.mul (Nat.succ (nat_lit 9)) ec70422_1646_1_508) Bool.true :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ ec70422_1646_1_938 n ec70422_1646_1_508 Bool.true (nat_lit 9) (ec70422_1646_1_1605 n hn)

omit [Fintype I] in
theorem ec70422_1646_1_1607 :
    ∀ (n K : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1233 n K) (Nat.mul (Nat.succ (nat_lit 1073740287)) ec70422_1646_1_959) Bool.false :=
  fun (n K : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ ec70422_1646_1_1237 n K ec70422_1646_1_959 Bool.false (nat_lit 1073740287) (ec70422_1646_1_1598 n K hn)

omit [Fintype I] in
theorem ec70422_1646_1_1608 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_926 n) ec70422_1646_1_323 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_926 n) (Nat.add ec70422_1646_1_561 ec70422_1646_1_323) (Bool.or Bool.true Bool.true) :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ ec70422_1646_1_941 n ec70422_1646_1_561 ec70422_1646_1_323 Bool.true Bool.true (ec70422_1646_1_1606 n hn)

omit [Fintype I] in
theorem ec70422_1646_1_1611 :
    ∀ (n K : Real), @Eq.{1} Real (ec70422_1646_1_795 n K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70422_1646_1_519 n) (ec70422_1646_1_353 K)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1245 n K) (Nat.add ec70422_1646_1_720 ec70422_1646_1_995) Bool.false :=
  fun (n K : Real) ↦ ec70422_1646_1_1254 n K (ec70422_1646_1_795 n K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70422_1646_1_519 n) (ec70422_1646_1_353 K)) ec70422_1646_1_720 ec70422_1646_1_995 (ec70422_1646_1_1249 n K ec70422_1646_1_345 (ec70422_1646_1_795 n K) (ec70422_1646_1_1131 n K) (ec70422_1646_1_1333 n K)) (ec70422_1646_1_1425 n K)

omit [Fintype I] in
theorem ec70422_1646_1_1617 :
    ∀ (n K : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1233 n K) ec70422_1646_1_1132 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1233 n K) (Nat.add ec70422_1646_1_971 ec70422_1646_1_1132) (Bool.or Bool.false Bool.true) :=
  fun (n K : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ ec70422_1646_1_1239 n K ec70422_1646_1_971 ec70422_1646_1_1132 Bool.false Bool.true (ec70422_1646_1_1607 n K hn)

omit [Fintype I] in
theorem ec70422_1646_1_1620 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_926 n) (Nat.add ec70422_1646_1_561 ec70422_1646_1_323) (Bool.or Bool.true Bool.true) :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ ec70422_1646_1_1608 n hn (ec70422_1646_1_938 n ec70422_1646_1_280 Bool.true (nat_lit 8145) (ec70422_1646_1_940 n OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70422_1646_1_89 (nat_lit 0) ec70422_1646_1_213 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec70422_1646_1_926 n)) (ec70422_1646_1_1260 n) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

omit [Fintype I] in
theorem ec70422_1646_1_1621 :
    ∀ (n K : Real), @LE.le.{0} Real Real.instLE (ec70422_1646_1_391 n) (ec70422_1646_1_23 K) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1233 n K) (Nat.add ec70422_1646_1_746 ec70422_1646_1_581) Bool.false :=
  fun (n K : Real) ↦ ec70422_1646_1_1238 n K (ec70422_1646_1_391 n) (ec70422_1646_1_23 K) ec70422_1646_1_746 ec70422_1646_1_581 (ec70422_1646_1_1230 n K ec70422_1646_1_357 (ec70422_1646_1_391 n) (ec70422_1646_1_1104 n K) (ec70422_1646_1_1338 n K)) (ec70422_1646_1_1457 n K)

omit [Fintype I] in
theorem ec70422_1646_1_1622 :
    ∀ (n K : Real), @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) n (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))) K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1233 n K) (Nat.add ec70422_1646_1_746 ec70422_1646_1_581) Bool.false :=
  fun (n K : Real) (hK : @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) n (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))) K) ↦ ec70422_1646_1_1621 n K (ec70422_1646_1_638 n K hK)

omit [Fintype I] in
theorem ec70422_1646_1_1624 :
    ∀ (n K : Real), @Eq.{1} Real ec70422_1646_1_46 ec70422_1646_1_388 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1233 n K) (Nat.add ec70422_1646_1_624 ec70422_1646_1_703) Bool.false :=
  fun (n K : Real) ↦ ec70422_1646_1_1445 n K (ec70422_1646_1_1234 n K ec70422_1646_1_309 ec70422_1646_1_46 (ec70422_1646_1_1083 n K) (ec70422_1646_1_1351 n K))

omit [Fintype I] in
theorem ec70422_1646_1_1625 :
    ∀ (n K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1646_1_1233 n K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70422_1646_1_340 n) ec70422_1646_1_140) (Nat.add ec70422_1646_1_759 ec70422_1646_1_571) :=
  fun (n K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec70422_1646_1_1233 n K) (ec70422_1646_1_340 n) ec70422_1646_1_140 ec70422_1646_1_759 ec70422_1646_1_571 (ec70422_1646_1_1234 n K ec70422_1646_1_378 (ec70422_1646_1_340 n) (ec70422_1646_1_1137 n K) (ec70422_1646_1_1332 n K)) (ec70422_1646_1_1492 n K)

omit [Fintype I] in
theorem ec70422_1646_1_1626 :
    ∀ (n K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1233 n K) (Nat.add ec70422_1646_1_624 ec70422_1646_1_703) Bool.false :=
  fun (n K : Real) ↦ ec70422_1646_1_1624 n K (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false)

omit [Fintype I] in
theorem ec70422_1646_1_1629 :
    ∀ (n K : Real), @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) n (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))) K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1233 n K) (Nat.mul (Nat.succ (nat_lit 255)) ec70422_1646_1_923) Bool.false :=
  fun (n K : Real) (hK : @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) n (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))) K) ↦ ec70422_1646_1_1237 n K ec70422_1646_1_923 Bool.false (nat_lit 255) (ec70422_1646_1_1622 n K hK)

omit [Fintype I] in
theorem ec70422_1646_1_1634 :
    ∀ (n K : Real), @LE.le.{0} Real Real.instLE ec70422_1646_1_413 ec70422_1646_1_94 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1233 n K) (Nat.add ec70422_1646_1_640 ec70422_1646_1_742) Bool.false :=
  fun (n K : Real) ↦ ec70422_1646_1_1467 n K (ec70422_1646_1_1242 n K ec70422_1646_1_44 ec70422_1646_1_715 (nat_lit 256) (ec70422_1646_1_1234 n K ec70422_1646_1_337 ec70422_1646_1_44 (ec70422_1646_1_1094 n K) (ec70422_1646_1_1345 n K)))

omit [Fintype I] in
theorem ec70422_1646_1_1635 :
    ∀ (n K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1233 n K) (Nat.add ec70422_1646_1_640 ec70422_1646_1_742) Bool.false :=
  fun (n K : Real) ↦ ec70422_1646_1_1634 n K ec70422_1646_1_262

omit [Fintype I] in
theorem ec70422_1646_1_1636 :
    ∀ (n K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1233 n K) (Nat.mul (Nat.succ (nat_lit 1073740287)) ec70422_1646_1_920) Bool.false :=
  fun (n K : Real) ↦ ec70422_1646_1_1237 n K ec70422_1646_1_920 Bool.false (nat_lit 1073740287) (ec70422_1646_1_1626 n K)

omit [Fintype I] in
theorem ec70422_1646_1_1643 :
    ∀ (n K : Real), @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) n (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))) K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1233 n K) ec70422_1646_1_1058 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1233 n K) (Nat.add ec70422_1646_1_947 ec70422_1646_1_1058) (Bool.or Bool.false Bool.true) :=
  fun (n K : Real) (hK : @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) n (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))) K) ↦ ec70422_1646_1_1239 n K ec70422_1646_1_947 ec70422_1646_1_1058 Bool.false Bool.true (ec70422_1646_1_1629 n K hK)

omit [Fintype I] in
theorem ec70422_1646_1_1644 :
    ∀ (n K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1233 n K) (Nat.mul (Nat.succ (nat_lit 4194297)) ec70422_1646_1_954) Bool.false :=
  fun (n K : Real) ↦ ec70422_1646_1_1237 n K ec70422_1646_1_954 Bool.false (nat_lit 4194297) (ec70422_1646_1_1635 n K)

omit [Fintype I] in
theorem ec70422_1646_1_1652 :
    ∀ (n K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1233 n K) ec70422_1646_1_963 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1233 n K) (Nat.add ec70422_1646_1_945 ec70422_1646_1_963) (Bool.or Bool.false Bool.false) :=
  fun (n K : Real) ↦ ec70422_1646_1_1239 n K ec70422_1646_1_945 ec70422_1646_1_963 Bool.false Bool.false (ec70422_1646_1_1636 n K)

omit [Fintype I] in
theorem ec70422_1646_1_1666 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_926 n) (Nat.add ec70422_1646_1_747 ec70422_1646_1_735) (Bool.or Bool.true Bool.true) :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ ec70422_1646_1_941 n ec70422_1646_1_747 ec70422_1646_1_735 Bool.true Bool.true (ec70422_1646_1_941 n ec70422_1646_1_341 ec70422_1646_1_524 Bool.false Bool.true (ec70422_1646_1_938 n ec70422_1646_1_316 Bool.false (nat_lit 79) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec70422_1646_1_926 n) ec70422_1646_1_133 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70422_1646_1_295 (nat_lit 0) (ec70422_1646_1_925 n ec70422_1646_1_33 ec70422_1646_1_133 ec70422_1646_1_242 (ec70422_1646_1_1172 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec70422_1646_1_926 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec70422_1646_1_133 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false)))) (ec70422_1646_1_938 n ec70422_1646_1_485 Bool.true (nat_lit 511) (ec70422_1646_1_940 n ec70422_1646_1_410 ec70422_1646_1_131 ec70422_1646_1_333 ec70422_1646_1_266 (ec70422_1646_1_939 n ec70422_1646_1_388 ec70422_1646_1_318 (nat_lit 10) (ec70422_1646_1_925 n ec70422_1646_1_68 ec70422_1646_1_388 ec70422_1646_1_414 (ec70422_1646_1_1138 n))) (ec70422_1646_1_937 n ec70422_1646_1_89 ec70422_1646_1_213 (nat_lit 7) (ec70422_1646_1_1260 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 680) ec70422_1646_1_74 ec70422_1646_1_577 (Nat.add ec70422_1646_1_233 ec70422_1646_1_166) ec70422_1646_1_410 ec70422_1646_1_131 (Nat.mul (nat_lit 10) ec70422_1646_1_162) (Nat.mul (nat_lit 7) ec70422_1646_1_118) (ec70422_1646_1_669 ec70422_1646_1_388 ec70422_1646_1_162 (nat_lit 10) (ec70422_1646_1_651 ec70422_1646_1_37 ec70422_1646_1_388 ec70422_1646_1_253 ec70422_1646_1_654)) (ec70422_1646_1_670 ec70422_1646_1_89 ec70422_1646_1_118 (nat_lit 7) (ec70422_1646_1_659 (nat_lit 1) ec70422_1646_1_89 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec70422_1646_1_1023)) (nat_lit 9) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec70422_1646_1_655 ec70422_1646_1_409 ec70422_1646_1_150 ec70422_1646_1_233 ec70422_1646_1_166 (ec70422_1646_1_670 ec70422_1646_1_388 ec70422_1646_1_174 (nat_lit 100) (ec70422_1646_1_659 ec70422_1646_1_37 ec70422_1646_1_388 ec70422_1646_1_253 ec70422_1646_1_654)) (ec70422_1646_1_669 ec70422_1646_1_89 ec70422_1646_1_115 (nat_lit 70) (ec70422_1646_1_651 (nat_lit 1) ec70422_1646_1_89 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec70422_1646_1_1023)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2))))) (ec70422_1646_1_1620 n hn)

omit [Fintype I] in
theorem ec70422_1646_1_1685 :
    ∀ (n K : Real), @LT.lt.{0} Real Real.instLT (ec70422_1646_1_394 n) (ec70422_1646_1_445 n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1233 n K) (Nat.add ec70422_1646_1_820 ec70422_1646_1_934) Bool.true :=
  fun (n K : Real) ↦ ec70422_1646_1_1235 n K (ec70422_1646_1_394 n) (ec70422_1646_1_445 n) ec70422_1646_1_820 ec70422_1646_1_934 (ec70422_1646_1_1240 n K (ec70422_1646_1_375 n) ec70422_1646_1_782 (nat_lit 65536) (ec70422_1646_1_1230 n K ec70422_1646_1_398 (ec70422_1646_1_375 n) (ec70422_1646_1_1149 n K) (ec70422_1646_1_1323 n K))) (ec70422_1646_1_1625 n K)

omit [Fintype I] in
theorem ec70422_1646_1_1686 :
    ∀ (n K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1233 n K) (Nat.add ec70422_1646_1_820 ec70422_1646_1_934) Bool.true :=
  fun (n K : Real) ↦ ec70422_1646_1_1685 n K (ec70422_1646_1_474 n)

omit [Fintype I] in
theorem ec70422_1646_1_1691 :
    ∀ (n K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1233 n K) (Nat.mul (Nat.succ (nat_lit 255)) ec70422_1646_1_1055) Bool.true :=
  fun (n K : Real) ↦ ec70422_1646_1_1237 n K ec70422_1646_1_1055 Bool.true (nat_lit 255) (ec70422_1646_1_1686 n K)

omit [Fintype I] in
theorem ec70422_1646_1_1718 :
    ∀ (n K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1233 n K) (Nat.add ec70422_1646_1_945 ec70422_1646_1_963) (Bool.or Bool.false Bool.false) :=
  fun (n K : Real) ↦ ec70422_1646_1_1652 n K (ec70422_1646_1_1644 n K)

omit [Fintype I] in
theorem ec70422_1646_1_1722 :
    ∀ (n K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1233 n K) ec70422_1646_1_1161 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1233 n K) (Nat.add ec70422_1646_1_1093 ec70422_1646_1_1161) (Bool.or Bool.false Bool.true) :=
  fun (n K : Real) ↦ ec70422_1646_1_1239 n K ec70422_1646_1_1093 ec70422_1646_1_1161 Bool.false Bool.true (ec70422_1646_1_1718 n K)

omit [Fintype I] in
theorem ec70422_1646_1_1730 :
    ∀ (n K : Real), @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) n (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))) K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1233 n K) (Nat.add ec70422_1646_1_947 ec70422_1646_1_1058) (Bool.or Bool.false Bool.true) :=
  fun (n K : Real) (hK : @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) n (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))) K) ↦ ec70422_1646_1_1643 n K hK (ec70422_1646_1_1691 n K)

omit [Fintype I] in
theorem ec70422_1646_1_1745 :
    ∀ (n K : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) n (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))) K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1233 n K) (Nat.add ec70422_1646_1_971 ec70422_1646_1_1132) (Bool.or Bool.false Bool.true) :=
  fun (n K : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) (hK : @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) n (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))) K) ↦ ec70422_1646_1_1617 n K hn (ec70422_1646_1_1730 n K hK)

omit [Fintype I] in
theorem ec70422_1646_1_1754 :
    ∀ (n K : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) n (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))) K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1233 n K) (Nat.add ec70422_1646_1_1093 ec70422_1646_1_1161) (Bool.or Bool.false Bool.true) :=
  fun (n K : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) (hK : @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) n (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))) K) ↦ ec70422_1646_1_1722 n K (ec70422_1646_1_1745 n K hn hK)

omit [Fintype I] in
theorem ec70422_1646_1_1759 :
    ∀ (n K : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) n (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))) K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1233 n K) (Nat.add ec70422_1646_1_1205 ec70422_1646_1_1229) (Bool.or Bool.false Bool.true) :=
  fun (n K : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) (hK : @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) n (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))) K) ↦ ec70422_1646_1_1747 n K (ec70422_1646_1_1754 n K hn hK)

omit [Fintype I] in
theorem ec70422_1646_1_1760 :
    ∀ (n K : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1233 n K) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1233 n K) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1233 n K) (Nat.add k l) (Bool.or s t) :=
  fun (n K : Real) ↦ ec70422_1646_1_1239 n K

omit [Fintype I] in
theorem ec70422_1646_1_1761 :
    ∀ (n K : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) n (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))) K → Not (@LE.le.{0} Real Real.instLE (ec70422_1646_1_324 K) (ec70422_1646_1_502 n)) → False :=
  fun (n K : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) (hK : @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) n (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))) K) (h : Not (@LE.le.{0} Real Real.instLE (ec70422_1646_1_324 K) (ec70422_1646_1_502 n))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 45642365268) ec70422_1646_1_512 (ec70422_1646_1_1214 n K) (Nat.add ec70422_1646_1_1283 ec70422_1646_1_1286) (ec70422_1646_1_1760 n K ec70422_1646_1_1283 ec70422_1646_1_1286 Bool.true Bool.true (ec70422_1646_1_1760 n K ec70422_1646_1_1158 ec70422_1646_1_1185 Bool.true Bool.false (ec70422_1646_1_1760 n K ec70422_1646_1_1039 ec70422_1646_1_1095 Bool.true Bool.true (ec70422_1646_1_1760 n K ec70422_1646_1_927 ec70422_1646_1_616 Bool.true Bool.true (ec70422_1646_1_1237 n K ec70422_1646_1_914 Bool.true (nat_lit 255) (ec70422_1646_1_1640 n K (ec70422_1646_1_556 n (ec70422_1646_1_334 K) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec70422_1646_1_324 K) (ec70422_1646_1_502 n) h) (ec70422_1646_1_1295 n hn)))) (ec70422_1646_1_1524 n K)) (ec70422_1646_1_1713 n K)) (ec70422_1646_1_1733 n K)) (ec70422_1646_1_1759 n K hn hK)) (@Eq.refl.{1} Bool Bool.true)

omit [Fintype I] in
theorem ec70422_1646_1_1762 :
    ∀ (n K : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) n (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))) K → @LE.le.{0} Real Real.instLE (ec70422_1646_1_324 K) (ec70422_1646_1_502 n) :=
  fun (n K : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) (hK : @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) n (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))) K) ↦ @Classical.byContradiction (@LE.le.{0} Real Real.instLE (ec70422_1646_1_324 K) (ec70422_1646_1_502 n)) (ec70422_1646_1_1761 n K hn hK)

omit [Fintype I] in
theorem ec70422_1646_1_1763 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) n (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))) K → And (@LE.le.{0} Real Real.instLE (ec70422_1646_1_763 n K) (ec70422_1646_1_502 n)) (@LE.le.{0} Real Real.instLE (ec70422_1646_1_854 n K I ec_h0) ec70422_1646_1_89) → And (@LE.le.{0} Real Real.instLE (ec70422_1646_1_324 K) (ec70422_1646_1_502 n)) (And (@LE.le.{0} Real Real.instLE (ec70422_1646_1_763 n K) (ec70422_1646_1_502 n)) (@LE.le.{0} Real Real.instLE (ec70422_1646_1_854 n K I ec_h0) ec70422_1646_1_89)) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) (hK : @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) n (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))) K) ↦ @And.intro (@LE.le.{0} Real Real.instLE (ec70422_1646_1_324 K) (ec70422_1646_1_502 n)) (And (@LE.le.{0} Real Real.instLE (ec70422_1646_1_763 n K) (ec70422_1646_1_502 n)) (@LE.le.{0} Real Real.instLE (ec70422_1646_1_854 n K I ec_h0) ec70422_1646_1_89)) (ec70422_1646_1_1762 n K hn hK)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_572 :
    Nat :=
  ec70422_1919_1_366 ec70422_1919_1_385

omit [Fintype I] in
theorem ec70422_1919_1_1194 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1919_1_837 n) (Nat.add ec70422_1919_1_572 ec70422_1919_1_626) (Bool.or Bool.false Bool.false) :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec70422_1919_1_837 n) ec70422_1919_1_572 ec70422_1919_1_626 Bool.false Bool.false (ec70422_1919_1_880 n ec70422_1919_1_202 ec70422_1919_1_543 ec70422_1919_1_347 ec70422_1919_1_385 (ec70422_1919_1_848 n ec70422_1919_1_125 ec70422_1919_1_252 (nat_lit 425) (ec70422_1919_1_810 n (nat_lit 1) ec70422_1919_1_125 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2724)) (ec70422_1919_1_1096 n))) (ec70422_1919_1_868 n ec70422_1919_1_520 ec70422_1919_1_335 (nat_lit 128) (ec70422_1919_1_808 n ec70422_1919_1_16 ec70422_1919_1_520 ec70422_1919_1_332 (ec70422_1919_1_1033 n))) ec70422_1919_1_1177) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec70422_1919_1_837 n) ec70422_1919_1_581 Bool.false (nat_lit 127) (ec70422_1919_1_880 n ec70422_1919_1_520 (ec70422_1919_1_55 n) ec70422_1919_1_336 ec70422_1919_1_419 (ec70422_1919_1_810 n ec70422_1919_1_16 ec70422_1919_1_520 ec70422_1919_1_332 (ec70422_1919_1_1033 n)) (ec70422_1919_1_808 n ec70422_1919_1_104 (ec70422_1919_1_55 n) ec70422_1919_1_717 (ec70422_1919_1_836 n)) (ec70422_1919_1_1148 n hn)))

omit [Fintype I] in
theorem ec70422_1919_1_1198 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → @LE.le.{0} Real Real.instLE ec70422_1919_1_202 (ec70422_1919_1_112 n) :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ ec70422_1919_1_235 (ec70422_1919_1_751 n) (Nat.add ec70422_1919_1_572 ec70422_1919_1_626) ec70422_1919_1_202 (ec70422_1919_1_112 n) ec70422_1919_1_300 (Nat.mul (nat_lit 128) ec70422_1919_1_428) (ec70422_1919_1_868 n ec70422_1919_1_125 ec70422_1919_1_219 (nat_lit 425) (ec70422_1919_1_808 n (nat_lit 1) ec70422_1919_1_125 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2724)) (ec70422_1919_1_1096 n))) (ec70422_1919_1_848 n (ec70422_1919_1_55 n) ec70422_1919_1_428 (nat_lit 128) (ec70422_1919_1_810 n ec70422_1919_1_104 (ec70422_1919_1_55 n) ec70422_1919_1_717 (ec70422_1919_1_836 n))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (ec70422_1919_1_1194 n hn)

omit [Fintype I] in
theorem ec70422_1919_1_1200 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1919_1_785 n) (Nat.add ec70422_1919_1_333 ec70422_1919_1_455) Bool.false :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec70422_1919_1_785 n) ec70422_1919_1_202 (ec70422_1919_1_112 n) ec70422_1919_1_333 ec70422_1919_1_455 (ec70422_1919_1_831 n ec70422_1919_1_125 ec70422_1919_1_237 (nat_lit 425) (ec70422_1919_1_784 n (nat_lit 1) ec70422_1919_1_125 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 18208)) (ec70422_1919_1_1094 n))) (ec70422_1919_1_821 n (ec70422_1919_1_55 n) ec70422_1919_1_391 (nat_lit 128) (ec70422_1919_1_795 n ec70422_1919_1_79 (ec70422_1919_1_55 n) (ec70422_1919_1_700 n) (ec70422_1919_1_803 n))) (ec70422_1919_1_1198 n hn)

omit [Fintype I] in
theorem ec70422_1919_1_1201 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1919_1_785 n) (Nat.mul (Nat.succ (nat_lit 7)) ec70422_1919_1_608) Bool.false :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ ec70422_1919_1_827 n ec70422_1919_1_608 Bool.false (nat_lit 7) (ec70422_1919_1_1200 n hn)

omit [Fintype I] in
theorem ec70422_1919_1_1202 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1919_1_785 n) ec70422_1919_1_649 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1919_1_785 n) (Nat.add ec70422_1919_1_653 ec70422_1919_1_649) (Bool.or Bool.false Bool.false) :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec70422_1919_1_785 n) ec70422_1919_1_653 ec70422_1919_1_649 Bool.false Bool.false (ec70422_1919_1_1201 n hn)

omit [Fintype I] in
theorem ec70422_1919_1_1203 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1919_1_785 n) (Nat.add ec70422_1919_1_653 ec70422_1919_1_649) (Bool.or Bool.false Bool.false) :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ ec70422_1919_1_1202 n hn (ec70422_1919_1_827 n ec70422_1919_1_597 Bool.false (nat_lit 127) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec70422_1919_1_785 n) (ec70422_1919_1_100 n) (ec70422_1919_1_515 n) ec70422_1919_1_467 ec70422_1919_1_315 (ec70422_1919_1_831 n (ec70422_1919_1_55 n) ec70422_1919_1_413 (nat_lit 8) (ec70422_1919_1_784 n ec70422_1919_1_79 (ec70422_1919_1_55 n) (ec70422_1919_1_700 n) (ec70422_1919_1_803 n))) (ec70422_1919_1_795 n ec70422_1919_1_31 (ec70422_1919_1_515 n) ec70422_1919_1_316 (ec70422_1919_1_1031 n)) (ec70422_1919_1_378 n)))

omit [Fintype I] in
theorem ec70422_1919_1_1206 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → @LE.le.{0} Real Real.instLE ec70422_1919_1_202 (ec70422_1919_1_536 n) :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 18208) ec70422_1919_1_135 (ec70422_1919_1_745 n) (Nat.add ec70422_1919_1_653 ec70422_1919_1_649) ec70422_1919_1_202 (ec70422_1919_1_536 n) (Nat.mul (nat_lit 425) ec70422_1919_1_257) (Nat.mul (nat_lit 16) ec70422_1919_1_283) (ec70422_1919_1_821 n ec70422_1919_1_125 ec70422_1919_1_257 (nat_lit 425) (ec70422_1919_1_795 n (nat_lit 1) ec70422_1919_1_125 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 18208)) (ec70422_1919_1_1094 n))) (ec70422_1919_1_831 n (ec70422_1919_1_515 n) ec70422_1919_1_283 (nat_lit 16) (ec70422_1919_1_784 n ec70422_1919_1_31 (ec70422_1919_1_515 n) ec70422_1919_1_316 (ec70422_1919_1_1031 n))) (nat_lit 7) (@Eq.refl.{1} Bool Bool.true) Bool.false (ec70422_1919_1_1203 n hn)

omit [Fintype I] in
theorem ec70422_1919_1_1212 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1919_1_989 n) (Nat.add ec70422_1919_1_420 ec70422_1919_1_501) Bool.false :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ ec70422_1919_1_995 n ec70422_1919_1_202 (ec70422_1919_1_536 n) ec70422_1919_1_420 ec70422_1919_1_501 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec70422_1919_1_989 n) ec70422_1919_1_125 ec70422_1919_1_339 (nat_lit 425) (ec70422_1919_1_988 n (nat_lit 1) ec70422_1919_1_125 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3492)) (ec70422_1919_1_1136 n))) (ec70422_1919_1_994 n (ec70422_1919_1_515 n) ec70422_1919_1_472 (nat_lit 16) (ec70422_1919_1_992 n ec70422_1919_1_137 (ec70422_1919_1_515 n) ec70422_1919_1_774 (ec70422_1919_1_990 n))) (ec70422_1919_1_1206 n hn)

omit [Fintype I] in
theorem ec70422_1919_1_1214 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1919_1_989 n) ec70422_1919_1_470 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1919_1_989 n) (Nat.add ec70422_1919_1_674 ec70422_1919_1_470) (Bool.or Bool.false Bool.true) :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ ec70422_1919_1_993 n ec70422_1919_1_674 ec70422_1919_1_470 Bool.false Bool.true (ec70422_1919_1_1212 n hn)

omit [Fintype I] in
theorem ec70422_1919_1_1216 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1919_1_989 n) (Nat.add ec70422_1919_1_674 ec70422_1919_1_470) (Bool.or Bool.false Bool.true) :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ ec70422_1919_1_1214 n hn (ec70422_1919_1_996 n ec70422_1919_1_397 Bool.true (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec70422_1919_1_989 n) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70422_1919_1_125 (nat_lit 0) ec70422_1919_1_324 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec70422_1919_1_989 n)) (ec70422_1919_1_1138 n) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

omit [Fintype I] in
theorem ec70422_1919_1_1225 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1919_1_989 n) (Nat.add ec70422_1919_1_765 ec70422_1919_1_769) (Bool.or Bool.false Bool.true) :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ ec70422_1919_1_993 n ec70422_1919_1_765 ec70422_1919_1_769 Bool.false Bool.true (ec70422_1919_1_993 n ec70422_1919_1_488 ec70422_1919_1_646 Bool.false Bool.false (ec70422_1919_1_996 n ec70422_1919_1_448 Bool.false (nat_lit 15) (ec70422_1919_1_995 n ec70422_1919_1_211 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70422_1919_1_408 (nat_lit 0) (ec70422_1919_1_988 n ec70422_1919_1_34 ec70422_1919_1_211 ec70422_1919_1_358 (ec70422_1919_1_1133 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec70422_1919_1_989 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec70422_1919_1_211 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.true)))) (ec70422_1919_1_996 n ec70422_1919_1_609 Bool.false (nat_lit 415) (ec70422_1919_1_995 n ec70422_1919_1_519 ec70422_1919_1_125 ec70422_1919_1_443 ec70422_1919_1_324 (ec70422_1919_1_988 n ec70422_1919_1_81 ec70422_1919_1_519 ec70422_1919_1_565 (ec70422_1919_1_1102 n)) (ec70422_1919_1_1138 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec70422_1919_1_519 ec70422_1919_1_125 ec70422_1919_1_667)))) (ec70422_1919_1_1216 n hn)

omit [Fintype I] in
theorem ec70422_1919_1_1226 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → @LT.lt.{0} Real Real.instLT ec70422_1919_1_669 (ec70422_1919_1_515 n) :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 3492) ec70422_1919_1_246 (ec70422_1919_1_974 n) (Nat.add ec70422_1919_1_765 ec70422_1919_1_769) ec70422_1919_1_669 (ec70422_1919_1_515 n) (Nat.add ec70422_1919_1_410 ec70422_1919_1_479) (ec70422_1919_1_278 ec70422_1919_1_137) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec70422_1919_1_989 n) ec70422_1919_1_211 ec70422_1919_1_542 ec70422_1919_1_410 ec70422_1919_1_479 (ec70422_1919_1_992 n ec70422_1919_1_34 ec70422_1919_1_211 ec70422_1919_1_358 (ec70422_1919_1_1133 n)) (ec70422_1919_1_994 n ec70422_1919_1_519 ec70422_1919_1_469 (nat_lit 26) (ec70422_1919_1_992 n ec70422_1919_1_81 ec70422_1919_1_519 ec70422_1919_1_565 (ec70422_1919_1_1102 n)))) (ec70422_1919_1_988 n ec70422_1919_1_137 (ec70422_1919_1_515 n) ec70422_1919_1_774 (ec70422_1919_1_990 n)) (nat_lit 15) (@Eq.refl.{1} Bool Bool.true) (ec70422_1919_1_1225 n hn)

omit [Fintype I] in
theorem ec70422_1919_1_1227 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec70422_1919_1_486 n) ec70422_1919_1_205 → False :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec70422_1919_1_486 n) ec70422_1919_1_205) (ec70422_1919_1_515 n) ec70422_1919_1_669 (ec70422_1919_1_106 (nat_lit 26) (ec70422_1919_1_486 n) ec70422_1919_1_125 (ec70422_1919_1_1149 n hn)) (ec70422_1919_1_1226 n hn)

omit [Fintype I] in
theorem ec70422_1919_1_1228 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → @LT.lt.{0} Real Real.instLT ec70422_1919_1_205 (ec70422_1919_1_486 n) :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ ec70422_1919_1_496 n ec70422_1919_1_205 (ec70422_1919_1_1227 n hn)

omit [Fintype I] in
theorem ec70422_1919_1_1236 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1919_1_1117 n) (Nat.add ec70422_1919_1_576 ec70422_1919_1_602) Bool.true :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ ec70422_1919_1_1120 n ec70422_1919_1_205 (ec70422_1919_1_486 n) ec70422_1919_1_576 ec70422_1919_1_602 (ec70422_1919_1_1124 n ec70422_1919_1_125 ec70422_1919_1_541 (nat_lit 67108864) (ec70422_1919_1_1119 n ec70422_1919_1_10 ec70422_1919_1_125 (ec70422_1919_1_433 n) (ec70422_1919_1_1173 n))) (ec70422_1919_1_1172 n) (ec70422_1919_1_1228 n hn)

omit [Fintype I] in
theorem ec70422_1919_1_1237 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1919_1_1117 n) (Nat.mul (Nat.succ (nat_lit 2)) ec70422_1919_1_775) Bool.true :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ ec70422_1919_1_1123 n ec70422_1919_1_775 Bool.true (nat_lit 2) (ec70422_1919_1_1236 n hn)

omit [Fintype I] in
theorem ec70422_1919_1_1238 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1919_1_1117 n) ec70422_1919_1_776 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1919_1_1117 n) (Nat.add ec70422_1919_1_814 ec70422_1919_1_776) (Bool.or Bool.true Bool.true) :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ ec70422_1919_1_1121 n ec70422_1919_1_814 ec70422_1919_1_776 Bool.true Bool.true (ec70422_1919_1_1237 n hn)

omit [Fintype I] in
theorem ec70422_1919_1_1276 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1919_1_1117 n) (Nat.add ec70422_1919_1_814 ec70422_1919_1_776) (Bool.or Bool.true Bool.true) :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ ec70422_1919_1_1238 n hn (ec70422_1919_1_1272 n hn)

omit [Fintype I] in
theorem ec70422_1919_1_1277 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1919_1_1117 n) (Nat.add ec70422_1919_1_984 ec70422_1919_1_1013) (Bool.or Bool.false Bool.true) :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ ec70422_1919_1_1195 n (ec70422_1919_1_1276 n hn)

omit [Fintype I] in
theorem ec70422_1919_1_1278 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1919_1_1117 n) (Nat.add ec70422_1919_1_1054 ec70422_1919_1_1058) (Bool.or Bool.false Bool.true) :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ ec70422_1919_1_1220 n (ec70422_1919_1_1277 n hn)

omit [Fintype I] in
theorem ec70422_1919_1_1279 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → Not (@LE.le.{0} Real Real.instLE (ec70422_1919_1_951 n) (ec70422_1919_1_486 n)) → False :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) (h : Not (@LE.le.{0} Real Real.instLE (ec70422_1919_1_951 n) (ec70422_1919_1_486 n))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 805306744) ec70422_1919_1_493 (ec70422_1919_1_1108 n) (Nat.add ec70422_1919_1_1126 ec70422_1919_1_1132) (ec70422_1919_1_1121 n ec70422_1919_1_1126 ec70422_1919_1_1132 Bool.true Bool.true (ec70422_1919_1_1213 n hn (ec70422_1919_1_1121 n ec70422_1919_1_903 ec70422_1919_1_1043 Bool.true Bool.false (ec70422_1919_1_1123 n ec70422_1919_1_846 Bool.true (nat_lit 4) (ec70422_1919_1_1120 n (ec70422_1919_1_486 n) (ec70422_1919_1_951 n) ec70422_1919_1_603 ec70422_1919_1_635 (ec70422_1919_1_1119 n ec70422_1919_1_161 (ec70422_1919_1_486 n) (ec70422_1919_1_673 n) (ec70422_1919_1_1170 n)) (ec70422_1919_1_1118 n ec70422_1919_1_265 (ec70422_1919_1_951 n) (ec70422_1919_1_902 n) (ec70422_1919_1_1166 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec70422_1919_1_951 n) (ec70422_1919_1_486 n) h))) (ec70422_1919_1_1205 n))) (ec70422_1919_1_1278 n hn)) (@Eq.refl.{1} Bool Bool.true)

omit [Fintype I] in
theorem ec70422_1919_1_1280 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → @LE.le.{0} Real Real.instLE (ec70422_1919_1_951 n) (ec70422_1919_1_486 n) :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ @Classical.byContradiction (@LE.le.{0} Real Real.instLE (ec70422_1919_1_951 n) (ec70422_1919_1_486 n)) (ec70422_1919_1_1279 n hn)

omit [Fintype I] in
theorem ec70422_1919_1_1281 :
    ∀ (n : Real) (m : Nat) (I : Type) (ec_h0 : Fintype.{0} I), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast (@Fintype.card.{0} I ec_h0)) n → ∀ (p : Nat), @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec70422_1919_1_486 n) (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))) (ec70422_1919_1_249 n) → @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec70422_1919_1_249 n) (@OfNat.ofNat.{0} Nat (nat_lit 20) (instOfNatNat (nat_lit 20))))) (@Nat.cast.{0} Real Real.instNatCast m) → @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) p → @OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.AtScale I ec_h0 m p (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (@Nat.cast.{0} Real Real.instNatCast m) (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (@Nat.cast.{0} Real Real.instNatCast p) m)) (ec70422_1919_1_330 n) (ec70422_1919_1_466 n) (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) (ec70422_1919_1_249 n)) :=
  fun (n : Real) (m : Nat) (I : Type) (ec_h0 : Fintype.{0} I) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) (hi : @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast (@Fintype.card.{0} I ec_h0)) n) (p : Nat) ↦ ec70422_1919_1_1275 n m I ec_h0 hn hi p (ec70422_1919_1_1280 n hn)

omit [Fintype I] in
theorem ec70422_1919_1_1282 :
    ∀ (n : Real) (m : Nat) (I : Type) (ec_h0 : Fintype.{0} I), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast (@Fintype.card.{0} I ec_h0)) n → ∀ (p : Nat), @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec70422_1919_1_249 n) (@OfNat.ofNat.{0} Nat (nat_lit 20) (instOfNatNat (nat_lit 20))))) (@Nat.cast.{0} Real Real.instNatCast m) → @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) p → @OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.AtScale I ec_h0 m p (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (@Nat.cast.{0} Real Real.instNatCast m) (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (@Nat.cast.{0} Real Real.instNatCast p) m)) (ec70422_1919_1_330 n) (ec70422_1919_1_466 n) (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) (ec70422_1919_1_249 n)) :=
  fun (n : Real) (m : Nat) (I : Type) (ec_h0 : Fintype.{0} I) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) (hi : @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast (@Fintype.card.{0} I ec_h0)) n) (p : Nat) ↦ ec70422_1919_1_1281 n m I ec_h0 hn hi p (@Eq.mpr.{0} (@LE.le.{0} Real Real.instLE (Real.exp (ec70422_1919_1_692 n)) (ec70422_1919_1_249 n)) (@LE.le.{0} Real Real.instLE (Real.exp (ec70422_1919_1_651 n)) (ec70422_1919_1_249 n)) (@id.{0} (@Eq.{1} Prop (@LE.le.{0} Real Real.instLE (Real.exp (ec70422_1919_1_692 n)) (ec70422_1919_1_249 n)) (@LE.le.{0} Real Real.instLE (Real.exp (ec70422_1919_1_651 n)) (ec70422_1919_1_249 n))) (@ec70422_1919_1_14 (ec70422_1919_1_692 n) (ec70422_1919_1_651 n) (fun (_a : Real) ↦ @LE.le.{0} Real Real.instLE (Real.exp _a) (ec70422_1919_1_249 n)) (@Eq.symm.{1} Real (ec70422_1919_1_651 n) (ec70422_1919_1_692 n) (@pow_mul.{0} Real Real.instMonoid n ec70422_1919_1_109 ec70422_1919_1_109)))) (ec70422_1919_1_17 n hn))

omit [Fintype I] in
theorem ec70422_1919_1_1283 :
    ∀ (n : Real) (m : Nat) (I : Type) (ec_h0 : Fintype.{0} I), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast (@Fintype.card.{0} I ec_h0)) n → @LE.le.{0} Real Real.instLE (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 6) (instOfNatNat (nat_lit 6))) n) (@Nat.cast.{0} Real Real.instNatCast m) → ∀ (p : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) p → @OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.AtScale I ec_h0 m p (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (@Nat.cast.{0} Real Real.instNatCast m) (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (@Nat.cast.{0} Real Real.instNatCast p) m)) (ec70422_1919_1_330 n) (ec70422_1919_1_466 n) (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) (ec70422_1919_1_249 n)) :=
  fun (n : Real) (m : Nat) (I : Type) (ec_h0 : Fintype.{0} I) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) (hi : @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast (@Fintype.card.{0} I ec_h0)) n) (hm : @LE.le.{0} Real Real.instLE (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 6) (instOfNatNat (nat_lit 6))) n) (@Nat.cast.{0} Real Real.instNatCast m)) (p : Nat) ↦ ec70422_1919_1_1282 n m I ec_h0 hn hi p (ec70422_1919_1_1270 n m hn hm)

omit [Fintype I] in
theorem ec70422_1919_1_1284 :
    ∀ (n : Real) (m : Nat) (I : Type) (ec_h0 : Fintype.{0} I), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast (@Fintype.card.{0} I ec_h0)) n → @LE.le.{0} Real Real.instLE (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 6) (instOfNatNat (nat_lit 6))) n) (@Nat.cast.{0} Real Real.instNatCast m) → ∀ (p : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) p → @OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.AtScale I ec_h0 m p (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (@Nat.cast.{0} Real Real.instNatCast m) (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (@Nat.cast.{0} Real Real.instNatCast p) m)) (ec70422_1919_1_330 n) (ec70422_1919_1_466 n) (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) (ec70422_1919_1_249 n)) :=
  fun (n : Real) (m : Nat) (I : Type) (ec_h0 : Fintype.{0} I) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) (hi : @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast (@Fintype.card.{0} I ec_h0)) n) (hm : @LE.le.{0} Real Real.instLE (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 6) (instOfNatNat (nat_lit 6))) n) (@Nat.cast.{0} Real Real.instNatCast m)) (p : Nat) (hp : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) p) ↦ ec70422_1919_1_1283 n m I ec_h0 hn hi hm p hp

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma census (hn : 10 ≤ n) (hi : Fintype.card I ≤ n)
    (hm : exp^[6] n ≤ m) (p : ℕ) (hp : 0 < p) :
    AtScale I m p ((m ^ 3 * p ^ m : ℕ) : ℝ) (generatorBound ⌊n⌋₊)
      (moveCost (n + 1)) (1 / exp^[3] n) := by
  exact (by rename_i ec_h0; exact (@Eq.mpr (@OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.AtScale I ec_h0 m p (ec70422_1919_1_730 m p) (ec70422_1919_1_330 n) (ec70422_1919_1_466 n) (ec70422_1919_1_564 n)) (@OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.AtScale I ec_h0 m p (ec70422_1919_1_961 m p) (ec70422_1919_1_330 n) (ec70422_1919_1_466 n) (ec70422_1919_1_564 n)) (@id (@Eq Prop (@OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.AtScale I ec_h0 m p (ec70422_1919_1_730 m p) (ec70422_1919_1_330 n) (ec70422_1919_1_466 n) (ec70422_1919_1_564 n)) (@OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.AtScale I ec_h0 m p (ec70422_1919_1_961 m p) (ec70422_1919_1_330 n) (ec70422_1919_1_466 n) (ec70422_1919_1_564 n))) (@congrFun' Real Prop (@OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.AtScale I ec_h0 m p (ec70422_1919_1_730 m p) (ec70422_1919_1_330 n) (ec70422_1919_1_466 n)) (@OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.AtScale I ec_h0 m p (ec70422_1919_1_961 m p) (ec70422_1919_1_330 n) (ec70422_1919_1_466 n)) (@congrFun' Real (Real → Prop) (@OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.AtScale I ec_h0 m p (ec70422_1919_1_730 m p) (ec70422_1919_1_330 n)) (@OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.AtScale I ec_h0 m p (ec70422_1919_1_961 m p) (ec70422_1919_1_330 n)) (@congrFun' Nat (Real → Real → Prop) (@OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.AtScale I ec_h0 m p (ec70422_1919_1_730 m p)) (@OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.AtScale I ec_h0 m p (ec70422_1919_1_961 m p)) (@congrArg Real (Nat → Real → Real → Prop) (ec70422_1919_1_730 m p) (ec70422_1919_1_961 m p) (@OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.AtScale I ec_h0 m p) (@Eq.trans Real (ec70422_1919_1_345 (ec70422_1919_1_725 m p)) (ec70422_1919_1_738 m (ec70422_1919_1_574 m p)) (ec70422_1919_1_961 m p) (@Nat.cast_mul Real ec70422_1919_1_56 (ec70422_1919_1_487 m) (ec70422_1919_1_436 m p)) (@congr Real Real (ec70422_1919_1_738 m) (ec70422_1919_1_746 m) (ec70422_1919_1_574 m p) (ec70422_1919_1_615 m p) (@congrArg Real (Real → Real) (ec70422_1919_1_636 m) (ec70422_1919_1_656 m) ec70422_1919_1_454 (ec70422_1919_1_6 m ec70422_1919_1_89)) (ec70422_1919_1_6 p m)))) (ec70422_1919_1_330 n)) (ec70422_1919_1_466 n)) (ec70422_1919_1_564 n))) (ec70422_1919_1_1284 n m I ec_h0 hn hi hm p hp)))

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_LabelLifts
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instLattice _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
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
local notation "M" => (C.m : ℝ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_903 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16528) ec23433_2402_1_289 (ec23433_2402_1_778 I A C n r ℓ)) (ec23433_2402_1_134 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23433_2402_1_289 ec23433_2402_1_90) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_785 I A C n r ℓ ec23433_2402_1_90 (ec23433_2402_1_134 I A C) (ec23433_2402_1_525 r ℓ) (ec23433_2402_1_899 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_908 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16528) ec23433_2402_1_289 (ec23433_2402_1_778 I A C n r ℓ) ec23433_2402_1_66 ec23433_2402_1_381 :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_792 I A C n r ℓ ec23433_2402_1_66 (ec23433_2402_1_204 r ℓ) ec23433_2402_1_381 (ec23433_2402_1_904 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_912 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16528) ec23433_2402_1_289 (ec23433_2402_1_778 I A C n r ℓ) ec23433_2402_1_18 ec23433_2402_1_167 :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_792 I A C n r ℓ ec23433_2402_1_18 ec23433_2402_1_253 ec23433_2402_1_167 (ec23433_2402_1_908 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_913 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16528) ec23433_2402_1_289 (ec23433_2402_1_778 I A C n r ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec23433_2402_1_253) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23433_2402_1_289 ec23433_2402_1_18) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_796 I A C n r ℓ ec23433_2402_1_18 ec23433_2402_1_253 ec23433_2402_1_167 (ec23433_2402_1_908 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_924 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r → ∀ (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_790 I A C n r ℓ) (Nat.add ec23433_2402_1_443 ec23433_2402_1_475) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) ↦ ec23433_2402_1_801 I A C n r ℓ ec23433_2402_1_247 (ec23433_2402_1_11 n) ec23433_2402_1_443 ec23433_2402_1_475 (ec23433_2402_1_796 I A C n r ℓ ec23433_2402_1_219 ec23433_2402_1_247 (ec23433_2402_1_748 I A C r ℓ) (ec23433_2402_1_877 I A C n r ℓ)) (ec23433_2402_1_785 I A C n r ℓ ec23433_2402_1_234 (ec23433_2402_1_11 n) (ec23433_2402_1_753 I A C r ℓ) (ec23433_2402_1_872 I A C n r ℓ)) (ec23433_2402_1_851 I A ec_h0 ec_h2 C n r h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_925 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r → ∀ (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_784 I A C n r ℓ) (Nat.add ec23433_2402_1_447 ec23433_2402_1_483) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) ↦ ec23433_2402_1_819 I A C n r ℓ ec23433_2402_1_247 (ec23433_2402_1_11 n) ec23433_2402_1_447 ec23433_2402_1_483 (ec23433_2402_1_793 I A C n r ℓ ec23433_2402_1_220 ec23433_2402_1_247 (ec23433_2402_1_747 I A C r ℓ) (ec23433_2402_1_879 I A C n r ℓ)) (ec23433_2402_1_787 I A C n r ℓ ec23433_2402_1_241 (ec23433_2402_1_11 n) (ec23433_2402_1_754 I A C r ℓ) (ec23433_2402_1_873 I A C n r ℓ)) (ec23433_2402_1_851 I A ec_h0 ec_h2 C n r h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_927 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec23433_2402_1_83 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_790 I A C n r ℓ) (Nat.add (nat_lit 0) ec23433_2402_1_303) Bool.true :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec23433_2402_1_790 I A C n r ℓ) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec23433_2402_1_83 (nat_lit 0) ec23433_2402_1_303 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec23433_2402_1_790 I A C n r ℓ)) (ec23433_2402_1_785 I A C n r ℓ (nat_lit 1) ec23433_2402_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16528)) (ec23433_2402_1_912 I A C n r ℓ))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_928 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_790 I A C n r ℓ) (Nat.add (nat_lit 0) ec23433_2402_1_303) Bool.true :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_927 I A C n r ℓ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_936 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_790 I A C n r ℓ) (Nat.mul (Nat.succ (nat_lit 849)) ec23433_2402_1_316) Bool.true :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_812 I A C n r ℓ ec23433_2402_1_316 Bool.true (nat_lit 849) (ec23433_2402_1_928 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_937 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r → ∀ (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_784 I A C n r ℓ) (Nat.mul (Nat.succ (nat_lit 255)) ec23433_2402_1_611) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) ↦ ec23433_2402_1_803 I A C n r ℓ ec23433_2402_1_611 Bool.false (nat_lit 255) (ec23433_2402_1_925 I A ec_h0 ec_h2 C n r h ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_939 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r → ∀ (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_790 I A C n r ℓ) (Nat.mul (Nat.succ (nat_lit 255)) ec23433_2402_1_616) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) ↦ ec23433_2402_1_812 I A C n r ℓ ec23433_2402_1_616 Bool.false (nat_lit 255) (ec23433_2402_1_924 I A ec_h0 ec_h2 C n r h ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_949 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_790 I A C n r ℓ) ec23433_2402_1_545 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_790 I A C n r ℓ) (Nat.add ec23433_2402_1_357 ec23433_2402_1_545) (Bool.or Bool.true Bool.false) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_818 I A C n r ℓ ec23433_2402_1_357 ec23433_2402_1_545 Bool.true Bool.false (ec23433_2402_1_936 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_956 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), @Eq.{1} Real ec23433_2402_1_44 ec23433_2402_1_253 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_790 I A C n r ℓ) (Nat.add ec23433_2402_1_318 ec23433_2402_1_497) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_821 I A C n r ℓ ec23433_2402_1_253 ec23433_2402_1_44 ec23433_2402_1_318 ec23433_2402_1_497 (ec23433_2402_1_913 I A C n r ℓ) (ec23433_2402_1_785 I A C n r ℓ ec23433_2402_1_262 ec23433_2402_1_44 (ec23433_2402_1_767 I A C n r ℓ) (ec23433_2402_1_856 I A C n r ℓ))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_957 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_790 I A C n r ℓ) (Nat.add ec23433_2402_1_318 ec23433_2402_1_497) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_956 I A C n r ℓ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_962 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), @LE.le.{0} Real Real.instLE ec23433_2402_1_256 ec23433_2402_1_89 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_790 I A C n r ℓ) (Nat.add ec23433_2402_1_344 ec23433_2402_1_518) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_801 I A C n r ℓ ec23433_2402_1_256 ec23433_2402_1_89 ec23433_2402_1_344 ec23433_2402_1_518 (ec23433_2402_1_814 I A C n r ℓ ec23433_2402_1_253 ec23433_2402_1_318 (nat_lit 594) (ec23433_2402_1_913 I A C n r ℓ)) (ec23433_2402_1_813 I A C n r ℓ ec23433_2402_1_46 ec23433_2402_1_509 (nat_lit 256) (ec23433_2402_1_785 I A C n r ℓ ec23433_2402_1_275 ec23433_2402_1_46 (ec23433_2402_1_769 I A C n r ℓ) (ec23433_2402_1_788 I A C n r ℓ)))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_963 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_790 I A C n r ℓ) (Nat.add ec23433_2402_1_344 ec23433_2402_1_518) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_962 I A C n r ℓ ec23433_2402_1_188

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_971 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_790 I A C n r ℓ) (Nat.mul (Nat.succ (nat_lit 255)) ec23433_2402_1_579) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_812 I A C n r ℓ ec23433_2402_1_579 Bool.false (nat_lit 255) (ec23433_2402_1_957 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_972 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), @LE.le.{0} Real Real.instLE (ec23433_2402_1_11 n) (ec23433_2402_1_134 I A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_790 I A C n r ℓ) (Nat.add ec23433_2402_1_478 ec23433_2402_1_358) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_801 I A C n r ℓ (ec23433_2402_1_11 n) (ec23433_2402_1_134 I A C) ec23433_2402_1_478 ec23433_2402_1_358 (ec23433_2402_1_796 I A C n r ℓ ec23433_2402_1_234 (ec23433_2402_1_11 n) (ec23433_2402_1_753 I A C r ℓ) (ec23433_2402_1_872 I A C n r ℓ)) (ec23433_2402_1_903 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_974 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r → ∀ (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_784 I A C n r ℓ) (Nat.add ec23433_2402_1_476 ec23433_2402_1_393) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) ↦ ec23433_2402_1_948 I A C n r ℓ (ec23433_2402_1_853 I A ec_h0 ec_h2 C n r h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_978 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_790 I A C n r ℓ) ec23433_2402_1_633 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_790 I A C n r ℓ) (Nat.add ec23433_2402_1_595 ec23433_2402_1_633) (Bool.or Bool.false Bool.true) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_818 I A C n r ℓ ec23433_2402_1_595 ec23433_2402_1_633 Bool.false Bool.true (ec23433_2402_1_963 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_984 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_790 I A C n r ℓ) ec23433_2402_1_626 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_790 I A C n r ℓ) (Nat.add ec23433_2402_1_585 ec23433_2402_1_626) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_818 I A C n r ℓ ec23433_2402_1_585 ec23433_2402_1_626 Bool.false Bool.false (ec23433_2402_1_971 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_985 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r → ∀ (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_784 I A C n r ℓ) (Nat.mul (Nat.succ (nat_lit 255)) ec23433_2402_1_589) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) ↦ ec23433_2402_1_803 I A C n r ℓ ec23433_2402_1_589 Bool.false (nat_lit 255) (ec23433_2402_1_974 I A ec_h0 ec_h2 C n r h ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_995 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r → ∀ (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_790 I A C n r ℓ) (Nat.add ec23433_2402_1_478 ec23433_2402_1_358) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) ↦ ec23433_2402_1_972 I A C n r ℓ (ec23433_2402_1_853 I A ec_h0 ec_h2 C n r h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_997 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r → ∀ (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_784 I A C n r ℓ) ec23433_2402_1_727 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_784 I A C n r ℓ) (Nat.add ec23433_2402_1_597 ec23433_2402_1_727) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) ↦ ec23433_2402_1_823 I A C n r ℓ ec23433_2402_1_597 ec23433_2402_1_727 Bool.false Bool.false (ec23433_2402_1_985 I A ec_h0 ec_h2 C n r h ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1001 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r → ∀ (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_790 I A C n r ℓ) (Nat.mul (Nat.succ (nat_lit 255)) ec23433_2402_1_578) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) ↦ ec23433_2402_1_812 I A C n r ℓ ec23433_2402_1_578 Bool.false (nat_lit 255) (ec23433_2402_1_995 I A ec_h0 ec_h2 C n r h ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1005 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), @Eq.{1} Real (ec23433_2402_1_287 I A C) (ec23433_2402_1_182 I A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_790 I A C n r ℓ) (Nat.add ec23433_2402_1_433 ec23433_2402_1_384) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_809 I A C n r ℓ (ec23433_2402_1_287 I A C) (ec23433_2402_1_182 I A C) ec23433_2402_1_433 ec23433_2402_1_384 (ec23433_2402_1_796 I A C n r ℓ ec23433_2402_1_206 (ec23433_2402_1_287 I A C) (ec23433_2402_1_725 I A C r ℓ) (ec23433_2402_1_881 I A C n r ℓ)) (ec23433_2402_1_813 I A C n r ℓ (ec23433_2402_1_134 I A C) ec23433_2402_1_358 (nat_lit 2) (ec23433_2402_1_903 I A C n r ℓ))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1007 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_790 I A C n r ℓ) (Nat.add ec23433_2402_1_433 ec23433_2402_1_384) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_1005 I A C n r ℓ (ec23433_2402_1_230 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1011 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r → ∀ (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_790 I A C n r ℓ) ec23433_2402_1_649 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_790 I A C n r ℓ) (Nat.add ec23433_2402_1_587 ec23433_2402_1_649) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) ↦ ec23433_2402_1_818 I A C n r ℓ ec23433_2402_1_587 ec23433_2402_1_649 Bool.false Bool.false (ec23433_2402_1_1001 I A ec_h0 ec_h2 C n r h ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1012 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_790 I A C n r ℓ) (Nat.mul (Nat.succ (nat_lit 127)) ec23433_2402_1_572) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_812 I A C n r ℓ ec23433_2402_1_572 Bool.false (nat_lit 127) (ec23433_2402_1_1007 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1014 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_790 I A C n r ℓ) ec23433_2402_1_630 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_790 I A C n r ℓ) (Nat.add ec23433_2402_1_581 ec23433_2402_1_630) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_818 I A C n r ℓ ec23433_2402_1_581 ec23433_2402_1_630 Bool.false Bool.false (ec23433_2402_1_1012 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1015 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), @Eq.{1} Real (ec23433_2402_1_286 I A C) (ec23433_2402_1_174 I A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_790 I A C n r ℓ) (Nat.add ec23433_2402_1_382 ec23433_2402_1_400) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_821 I A C n r ℓ (ec23433_2402_1_174 I A C) (ec23433_2402_1_286 I A C) ec23433_2402_1_382 ec23433_2402_1_400 (ec23433_2402_1_814 I A C n r ℓ (ec23433_2402_1_134 I A C) ec23433_2402_1_369 (nat_lit 4) (ec23433_2402_1_796 I A C n r ℓ ec23433_2402_1_90 (ec23433_2402_1_134 I A C) (ec23433_2402_1_525 r ℓ) (ec23433_2402_1_899 I A C n r ℓ))) (ec23433_2402_1_785 I A C n r ℓ ec23433_2402_1_183 (ec23433_2402_1_286 I A C) (ec23433_2402_1_669 I A C r ℓ) (ec23433_2402_1_890 I A C n r ℓ))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1016 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23433_2402_1_790 I A C n r ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec23433_2402_1_286 I A C) (ec23433_2402_1_204 r ℓ))) (Nat.add ec23433_2402_1_394 ec23433_2402_1_339) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_798 I A C n r ℓ (ec23433_2402_1_286 I A C) (ec23433_2402_1_204 r ℓ) ec23433_2402_1_394 ec23433_2402_1_339 (ec23433_2402_1_796 I A C n r ℓ ec23433_2402_1_183 (ec23433_2402_1_286 I A C) (ec23433_2402_1_669 I A C r ℓ) (ec23433_2402_1_890 I A C n r ℓ)) (ec23433_2402_1_796 I A C n r ℓ ec23433_2402_1_66 (ec23433_2402_1_204 r ℓ) ec23433_2402_1_381 (ec23433_2402_1_904 I A C n r ℓ))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1017 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_790 I A C n r ℓ) (Nat.add ec23433_2402_1_382 ec23433_2402_1_400) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_1015 I A C n r ℓ (ec23433_2402_1_232 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1025 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_790 I A C n r ℓ) (Nat.mul (Nat.succ (nat_lit 127)) ec23433_2402_1_563) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_812 I A C n r ℓ ec23433_2402_1_563 Bool.false (nat_lit 127) (ec23433_2402_1_1017 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1027 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23433_2402_1_790 I A C n r ℓ) (ec23433_2402_1_460 I A C r ℓ) ec23433_2402_1_376 → @Eq.{1} Real (ec23433_2402_1_460 I A C r ℓ) (ec23433_2402_1_422 I A C r ℓ) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_790 I A C n r ℓ) (Nat.add ec23433_2402_1_554 ec23433_2402_1_376) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_821 I A C n r ℓ (ec23433_2402_1_422 I A C r ℓ) (ec23433_2402_1_460 I A C r ℓ) ec23433_2402_1_554 ec23433_2402_1_376 (ec23433_2402_1_1016 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1031 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_790 I A C n r ℓ) ec23433_2402_1_702 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_790 I A C n r ℓ) (Nat.add ec23433_2402_1_568 ec23433_2402_1_702) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_818 I A C n r ℓ ec23433_2402_1_568 ec23433_2402_1_702 Bool.false Bool.false (ec23433_2402_1_1025 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1042 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), @Eq.{1} Real ec23433_2402_1_253 ec23433_2402_1_83 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_790 I A C n r ℓ) (Nat.add ec23433_2402_1_306 ec23433_2402_1_314) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_821 I A C n r ℓ ec23433_2402_1_83 ec23433_2402_1_253 ec23433_2402_1_306 ec23433_2402_1_314 (ec23433_2402_1_796 I A C n r ℓ (nat_lit 1) ec23433_2402_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16528)) (ec23433_2402_1_912 I A C n r ℓ)) (ec23433_2402_1_785 I A C n r ℓ ec23433_2402_1_18 ec23433_2402_1_253 ec23433_2402_1_167 (ec23433_2402_1_908 I A C n r ℓ))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1043 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_790 I A C n r ℓ) (Nat.add ec23433_2402_1_306 ec23433_2402_1_314) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_1042 I A C n r ℓ ec23433_2402_1_334

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1048 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_790 I A C n r ℓ) (Nat.mul (Nat.succ (nat_lit 849)) ec23433_2402_1_539) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_812 I A C n r ℓ ec23433_2402_1_539 Bool.false (nat_lit 849) (ec23433_2402_1_1043 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1070 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), @Eq.{1} Real (ec23433_2402_1_460 I A C r ℓ) (ec23433_2402_1_422 I A C r ℓ) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_790 I A C n r ℓ) (Nat.add ec23433_2402_1_554 ec23433_2402_1_376) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_1027 I A C n r ℓ (ec23433_2402_1_785 I A C n r ℓ ec23433_2402_1_133 (ec23433_2402_1_460 I A C r ℓ) (ec23433_2402_1_561 I A C r ℓ) (ec23433_2402_1_896 I A C n r ℓ))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1071 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r → ∀ (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_790 I A C n r ℓ) (Nat.add ec23433_2402_1_585 ec23433_2402_1_626) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) ↦ ec23433_2402_1_984 I A C n r ℓ (ec23433_2402_1_939 I A ec_h0 ec_h2 C n r h ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1072 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r → ∀ (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_784 I A C n r ℓ) (Nat.add ec23433_2402_1_588 ec23433_2402_1_627) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) ↦ ec23433_2402_1_987 I A C n r ℓ (ec23433_2402_1_937 I A ec_h0 ec_h2 C n r h ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1073 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r → ∀ (ℓ : Nat), Nat.Prime ℓ → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_790 I A C n r ℓ) ec23433_2402_1_574 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_790 I A C n r ℓ) (Nat.add ec23433_2402_1_656 ec23433_2402_1_574) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ) ↦ ec23433_2402_1_818 I A C n r ℓ ec23433_2402_1_656 ec23433_2402_1_574 Bool.false Bool.false (ec23433_2402_1_1067 I A ec_h0 ec_h2 C n r h ℓ hp)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1076 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_790 I A C n r ℓ) (Nat.add ec23433_2402_1_581 ec23433_2402_1_630) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_1014 I A C n r ℓ (ec23433_2402_1_812 I A C n r ℓ ec23433_2402_1_623 Bool.false (nat_lit 255) (ec23433_2402_1_821 I A C n r ℓ ec23433_2402_1_50 ec23433_2402_1_247 ec23433_2402_1_492 ec23433_2402_1_450 (ec23433_2402_1_796 I A C n r ℓ ec23433_2402_1_251 ec23433_2402_1_50 (ec23433_2402_1_761 I A C n r ℓ) (ec23433_2402_1_868 I A C n r ℓ)) (ec23433_2402_1_785 I A C n r ℓ ec23433_2402_1_219 ec23433_2402_1_247 (ec23433_2402_1_748 I A C r ℓ) (ec23433_2402_1_877 I A C n r ℓ)) ec23433_2402_1_285))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1078 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r → ∀ (ℓ : Nat), Nat.Prime ℓ → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_790 I A C n r ℓ) (Nat.add ec23433_2402_1_554 ec23433_2402_1_376) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ) ↦ ec23433_2402_1_1070 I A C n r ℓ (ec23433_2402_1_862 I A ec_h0 ec_h2 C n r h ℓ hp)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1083 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r → ∀ (ℓ : Nat), Nat.Prime ℓ → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_790 I A C n r ℓ) (Nat.mul (Nat.succ (nat_lit 127)) ec23433_2402_1_648) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ) ↦ ec23433_2402_1_812 I A C n r ℓ ec23433_2402_1_648 Bool.false (nat_lit 127) (ec23433_2402_1_1078 I A ec_h0 ec_h2 C n r h ℓ hp)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1086 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r → ∀ (ℓ : Nat), Nat.Prime ℓ → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_784 I A C n r ℓ) (Nat.add ec23433_2402_1_552 ec23433_2402_1_349) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ) ↦ ec23433_2402_1_1077 I A C n r ℓ (ec23433_2402_1_863 I A ec_h0 ec_h2 C n r h ℓ hp)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1093 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r → ∀ (ℓ : Nat), Nat.Prime ℓ → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_784 I A C n r ℓ) (Nat.mul (Nat.succ (nat_lit 31)) ec23433_2402_1_643) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ) ↦ ec23433_2402_1_803 I A C n r ℓ ec23433_2402_1_643 Bool.false (nat_lit 31) (ec23433_2402_1_1086 I A ec_h0 ec_h2 C n r h ℓ hp)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1095 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r → ∀ (ℓ : Nat), Nat.Prime ℓ → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_784 I A C n r ℓ) ec23433_2402_1_665 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_784 I A C n r ℓ) (Nat.add ec23433_2402_1_646 ec23433_2402_1_665) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ) ↦ ec23433_2402_1_823 I A C n r ℓ ec23433_2402_1_646 ec23433_2402_1_665 Bool.false Bool.false (ec23433_2402_1_1093 I A ec_h0 ec_h2 C n r h ℓ hp)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1097 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_790 I A C n r ℓ) (Nat.add ec23433_2402_1_357 ec23433_2402_1_545) (Bool.or Bool.true Bool.false) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_949 I A C n r ℓ (ec23433_2402_1_1048 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1101 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r → ∀ (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_790 I A C n r ℓ) (Nat.add ec23433_2402_1_689 ec23433_2402_1_703) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) ↦ ec23433_2402_1_818 I A C n r ℓ ec23433_2402_1_689 ec23433_2402_1_703 Bool.false Bool.false (ec23433_2402_1_812 I A C n r ℓ ec23433_2402_1_684 Bool.false (nat_lit 255) (ec23433_2402_1_821 I A C n r ℓ ec23433_2402_1_177 ec23433_2402_1_50 ec23433_2402_1_640 ec23433_2402_1_491 (ec23433_2402_1_798 I A C n r ℓ ec23433_2402_1_86 ec23433_2402_1_46 ec23433_2402_1_515 ec23433_2402_1_510 (ec23433_2402_1_814 I A C n r ℓ ec23433_2402_1_44 ec23433_2402_1_496 (nat_lit 1) (ec23433_2402_1_796 I A C n r ℓ ec23433_2402_1_262 ec23433_2402_1_44 (ec23433_2402_1_767 I A C n r ℓ) (ec23433_2402_1_856 I A C n r ℓ))) (ec23433_2402_1_796 I A C n r ℓ ec23433_2402_1_275 ec23433_2402_1_46 (ec23433_2402_1_769 I A C n r ℓ) (ec23433_2402_1_788 I A C n r ℓ))) (ec23433_2402_1_785 I A C n r ℓ ec23433_2402_1_251 ec23433_2402_1_50 (ec23433_2402_1_761 I A C n r ℓ) (ec23433_2402_1_868 I A C n r ℓ)) ec23433_2402_1_187)) (ec23433_2402_1_1071 I A ec_h0 ec_h2 C n r h ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1102 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r → ∀ (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_784 I A C n r ℓ) (Nat.add ec23433_2402_1_690 ec23433_2402_1_701) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) ↦ ec23433_2402_1_823 I A C n r ℓ ec23433_2402_1_690 ec23433_2402_1_701 Bool.false Bool.false (ec23433_2402_1_803 I A C n r ℓ ec23433_2402_1_685 Bool.false (nat_lit 255) (ec23433_2402_1_805 I A C n r ℓ ec23433_2402_1_177 ec23433_2402_1_50 ec23433_2402_1_641 ec23433_2402_1_494 (ec23433_2402_1_799 I A C n r ℓ ec23433_2402_1_86 ec23433_2402_1_46 ec23433_2402_1_512 ec23433_2402_1_511 (ec23433_2402_1_811 I A C n r ℓ ec23433_2402_1_44 ec23433_2402_1_503 (nat_lit 1) (ec23433_2402_1_793 I A C n r ℓ ec23433_2402_1_261 ec23433_2402_1_44 (ec23433_2402_1_768 I A C n r ℓ) (ec23433_2402_1_858 I A C n r ℓ))) (ec23433_2402_1_793 I A C n r ℓ ec23433_2402_1_280 ec23433_2402_1_46 (ec23433_2402_1_771 I A C n r ℓ) (ec23433_2402_1_791 I A C n r ℓ))) (ec23433_2402_1_787 I A C n r ℓ ec23433_2402_1_249 ec23433_2402_1_50 (ec23433_2402_1_760 I A C n r ℓ) (ec23433_2402_1_867 I A C n r ℓ)) ec23433_2402_1_187)) (ec23433_2402_1_1072 I A ec_h0 ec_h2 C n r h ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1103 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r → ∀ (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_790 I A C n r ℓ) ec23433_2402_1_773 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_790 I A C n r ℓ) (Nat.add ec23433_2402_1_763 ec23433_2402_1_773) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) ↦ ec23433_2402_1_818 I A C n r ℓ ec23433_2402_1_763 ec23433_2402_1_773 Bool.false Bool.false (ec23433_2402_1_1101 I A ec_h0 ec_h2 C n r h ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1104 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r → ∀ (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_784 I A C n r ℓ) ec23433_2402_1_756 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_784 I A C n r ℓ) (Nat.add ec23433_2402_1_764 ec23433_2402_1_756) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) ↦ ec23433_2402_1_823 I A C n r ℓ ec23433_2402_1_764 ec23433_2402_1_756 Bool.false Bool.false (ec23433_2402_1_1102 I A ec_h0 ec_h2 C n r h ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1109 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r → ∀ (ℓ : Nat), Nat.Prime ℓ → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_790 I A C n r ℓ) (Nat.add ec23433_2402_1_587 ec23433_2402_1_649) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ) ↦ ec23433_2402_1_1011 I A ec_h0 ec_h2 C n r h ℓ (ec23433_2402_1_1083 I A ec_h0 ec_h2 C n r h ℓ hp)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1110 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r → ∀ (ℓ : Nat), Nat.Prime ℓ → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_790 I A C n r ℓ) ec23433_2402_1_718 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_790 I A C n r ℓ) (Nat.add ec23433_2402_1_715 ec23433_2402_1_718) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ) ↦ ec23433_2402_1_818 I A C n r ℓ ec23433_2402_1_715 ec23433_2402_1_718 Bool.false Bool.false (ec23433_2402_1_1109 I A ec_h0 ec_h2 C n r h ℓ hp)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1111 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_790 I A C n r ℓ) (Nat.add ec23433_2402_1_568 ec23433_2402_1_702) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_1031 I A C n r ℓ (ec23433_2402_1_1076 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1112 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_790 I A C n r ℓ) (Nat.add ec23433_2402_1_595 ec23433_2402_1_633) (Bool.or Bool.false Bool.true) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_978 I A C n r ℓ (ec23433_2402_1_1097 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1114 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_790 I A C n r ℓ) ec23433_2402_1_735 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_790 I A C n r ℓ) (Nat.add ec23433_2402_1_710 ec23433_2402_1_735) (Bool.or Bool.true Bool.false) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_818 I A C n r ℓ ec23433_2402_1_710 ec23433_2402_1_735 Bool.true Bool.false (ec23433_2402_1_1112 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1119 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r → ∀ (ℓ : Nat), Nat.Prime ℓ → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_784 I A C n r ℓ) (Nat.add ec23433_2402_1_646 ec23433_2402_1_665) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ) ↦ ec23433_2402_1_1095 I A ec_h0 ec_h2 C n r h ℓ hp (ec23433_2402_1_1061 I A ec_h0 ec_h2 C n r h ℓ hp)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1121 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r → ∀ (ℓ : Nat), Nat.Prime ℓ → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_784 I A C n r ℓ) (Nat.add ec23433_2402_1_597 ec23433_2402_1_727) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ) ↦ ec23433_2402_1_997 I A ec_h0 ec_h2 C n r h ℓ (ec23433_2402_1_1119 I A ec_h0 ec_h2 C n r h ℓ hp)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1124 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_790 I A C n r ℓ) (Nat.add ec23433_2402_1_710 ec23433_2402_1_735) (Bool.or Bool.true Bool.false) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_1114 I A C n r ℓ (ec23433_2402_1_1111 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1126 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_790 I A C n r ℓ) ec23433_2402_1_845 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_790 I A C n r ℓ) (Nat.add ec23433_2402_1_781 ec23433_2402_1_845) (Bool.or Bool.true Bool.false) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_818 I A C n r ℓ ec23433_2402_1_781 ec23433_2402_1_845 Bool.true Bool.false (ec23433_2402_1_1124 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1127 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r → ∀ (ℓ : Nat), Nat.Prime ℓ → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_784 I A C n r ℓ) (Nat.add ec23433_2402_1_764 ec23433_2402_1_756) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ) ↦ ec23433_2402_1_1104 I A ec_h0 ec_h2 C n r h ℓ (ec23433_2402_1_1121 I A ec_h0 ec_h2 C n r h ℓ hp)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1128 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r → ∀ (ℓ : Nat), Nat.Prime ℓ → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_784 I A C n r ℓ) (Nat.add ec23433_2402_1_810 ec23433_2402_1_843) (Bool.or Bool.true Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ) ↦ ec23433_2402_1_1125 I A C n r ℓ (ec23433_2402_1_1127 I A ec_h0 ec_h2 C n r h ℓ hp)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1136 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r → ∀ (ℓ : Nat), Nat.Prime ℓ → @LT.lt.{0} Real Real.instLT (ec23433_2402_1_549 I A C r ℓ) (ec23433_2402_1_458 I A C r ℓ) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ) ↦ ec23433_2402_1_1090 I A C n r ℓ (ec23433_2402_1_1128 I A ec_h0 ec_h2 C n r h ℓ hp)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1137 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r → ∀ (ℓ : Nat), Nat.Prime ℓ → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec23433_2402_1_439 I A C r ℓ) (ec23433_2402_1_457 I A C r ℓ) → False :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec23433_2402_1_439 I A C r ℓ) (ec23433_2402_1_457 I A C r ℓ)) (ec23433_2402_1_458 I A C r ℓ) (ec23433_2402_1_549 I A C r ℓ) (ec23433_2402_1_61 (nat_lit 1) (ec23433_2402_1_439 I A C r ℓ) (ec23433_2402_1_437 I A C r ℓ) (ec23433_2402_1_860 I A ec_h0 ec_h2 C n r h ℓ hp)) (ec23433_2402_1_1136 I A ec_h0 ec_h2 C n r h ℓ hp)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1138 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r → ∀ (ℓ : Nat), Nat.Prime ℓ → @LT.lt.{0} Real Real.instLT (ec23433_2402_1_457 I A C r ℓ) (ec23433_2402_1_439 I A C r ℓ) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec23433_2402_1_439 I A C r ℓ) (ec23433_2402_1_457 I A C r ℓ) (ec23433_2402_1_1137 I A ec_h0 ec_h2 C n r h ℓ hp)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1139 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r → ∀ (ℓ : Nat), Nat.Prime ℓ → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_734 I A C r ℓ) (Nat.add ec23433_2402_1_221 ec23433_2402_1_179) Bool.true :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ) ↦ ec23433_2402_1_741 I A C r ℓ (ec23433_2402_1_457 I A C r ℓ) (ec23433_2402_1_439 I A C r ℓ) ec23433_2402_1_221 ec23433_2402_1_179 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec23433_2402_1_734 I A C r ℓ) (ec23433_2402_1_437 I A C r ℓ) ec23433_2402_1_208 (nat_lit 2) (ec23433_2402_1_737 I A C r ℓ ec23433_2402_1_60 (ec23433_2402_1_437 I A C r ℓ) (ec23433_2402_1_675 I A C r ℓ) (ec23433_2402_1_847 I A C r ℓ))) (ec23433_2402_1_738 I A C r ℓ (nat_lit 1) (ec23433_2402_1_439 I A C r ℓ) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) (ec23433_2402_1_864 I A C r ℓ)) (ec23433_2402_1_1138 I A ec_h0 ec_h2 C n r h ℓ hp)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1140 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r → ∀ (ℓ : Nat), Nat.Prime ℓ → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_734 I A C r ℓ) (Nat.add ec23433_2402_1_479 ec23433_2402_1_305) (Bool.or Bool.false Bool.true) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ) ↦ ec23433_2402_1_742 I A C r ℓ ec23433_2402_1_479 ec23433_2402_1_305 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec23433_2402_1_734 I A C r ℓ) (ec23433_2402_1_622 I A C r ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec23433_2402_1_437 I A C r ℓ) (ec23433_2402_1_440 I A C r ℓ)) ec23433_2402_1_199 ec23433_2402_1_352 (ec23433_2402_1_737 I A C r ℓ ec23433_2402_1_24 (ec23433_2402_1_622 I A C r ℓ) (ec23433_2402_1_489 I A C r ℓ) (ec23433_2402_1_855 I A C r ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec23433_2402_1_734 I A C r ℓ) (ec23433_2402_1_437 I A C r ℓ) (ec23433_2402_1_440 I A C r ℓ) ec23433_2402_1_209 ec23433_2402_1_224 (ec23433_2402_1_854 I A C r ℓ) (ec23433_2402_1_738 I A C r ℓ ec23433_2402_1_109 (ec23433_2402_1_440 I A C r ℓ) (ec23433_2402_1_714 I A C r ℓ) (ec23433_2402_1_739 I A C r ℓ))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec23433_2402_1_437 I A C r ℓ) (ec23433_2402_1_440 I A C r ℓ))) (ec23433_2402_1_1139 I A ec_h0 ec_h2 C n r h ℓ hp)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1226 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r → ∀ (ℓ : Nat), Nat.Prime ℓ → Not (@LE.le.{0} Real Real.instLE (ec23433_2402_1_622 I A C r ℓ) (ec23433_2402_1_439 I A C r ℓ)) → False :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ) (h_1 : Not (@LE.le.{0} Real Real.instLE (ec23433_2402_1_622 I A C r ℓ) (ec23433_2402_1_439 I A C r ℓ))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 16528) ec23433_2402_1_289 (ec23433_2402_1_778 I A C n r ℓ) (Nat.add ec23433_2402_1_781 ec23433_2402_1_845) (ec23433_2402_1_1126 I A C n r ℓ (ec23433_2402_1_1103 I A ec_h0 ec_h2 C n r h ℓ (ec23433_2402_1_1110 I A ec_h0 ec_h2 C n r h ℓ hp (ec23433_2402_1_1073 I A ec_h0 ec_h2 C n r h ℓ hp (ec23433_2402_1_812 I A C n r ℓ ec23433_2402_1_566 Bool.false (nat_lit 127) (ec23433_2402_1_1002 I A C n r ℓ (ec23433_2402_1_61 (nat_lit 0) (ec23433_2402_1_1224 I A C r ℓ) (ec23433_2402_1_1225 I A C r ℓ) (ec23433_2402_1_859 I A ec_h0 ec_h2 C n r h ℓ hp) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken (ec23433_2402_1_1224 I A C r ℓ) (ec23433_2402_1_1225 I A C r ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 20) ec23433_2402_1_127 (ec23433_2402_1_730 I A C r ℓ) (Nat.add ec23433_2402_1_282 ec23433_2402_1_562) (ec23433_2402_1_1224 I A C r ℓ) (ec23433_2402_1_1225 I A C r ℓ) ec23433_2402_1_209 (ec23433_2402_1_152 ec23433_2402_1_109) (ec23433_2402_1_854 I A C r ℓ) (ec23433_2402_1_1222 I A C r ℓ ec23433_2402_1_109 (ec23433_2402_1_1225 I A C r ℓ) (ec23433_2402_1_714 I A C r ℓ) (ec23433_2402_1_739 I A C r ℓ)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec23433_2402_1_742 I A C r ℓ ec23433_2402_1_282 ec23433_2402_1_562 Bool.true Bool.true (ec23433_2402_1_741 I A C r ℓ (ec23433_2402_1_1221 I A C r ℓ) (ec23433_2402_1_1223 I A C r ℓ) ec23433_2402_1_160 ec23433_2402_1_191 (ec23433_2402_1_1222 I A C r ℓ (nat_lit 1) (ec23433_2402_1_1221 I A C r ℓ) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) (ec23433_2402_1_864 I A C r ℓ)) (ec23433_2402_1_738 I A C r ℓ ec23433_2402_1_24 (ec23433_2402_1_1223 I A C r ℓ) (ec23433_2402_1_489 I A C r ℓ) (ec23433_2402_1_855 I A C r ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec23433_2402_1_1223 I A C r ℓ) (ec23433_2402_1_1221 I A C r ℓ) h_1)) (ec23433_2402_1_1140 I A ec_h0 ec_h2 C n r h ℓ hp))))))))))) (@Eq.refl.{1} Bool Bool.true)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1227 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r → ∀ (ℓ : Nat), Nat.Prime ℓ → @LE.le.{0} Real Real.instLE (ec23433_2402_1_622 I A C r ℓ) (ec23433_2402_1_439 I A C r ℓ) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ) ↦ @Classical.byContradiction (@LE.le.{0} Real Real.instLE (ec23433_2402_1_622 I A C r ℓ) (ec23433_2402_1_439 I A C r ℓ)) (ec23433_2402_1_1226 I A ec_h0 ec_h2 C n r h ℓ hp)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1277 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r → ∀ (ℓ : Nat), Nat.Prime ℓ → @LE.le.{0} Real Real.instLE (ec23433_2402_1_622 I A C r ℓ) (ec23433_2402_1_439 I A C r ℓ) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ) ↦ ec23433_2402_1_1227 I A ec_h0 ec_h2 C n r h ℓ hp

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1300 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r → ∀ (ℓ : Nat), Nat.Prime ℓ → @LE.le.{0} Real Real.instLE (ec23433_2402_1_622 I A C r ℓ) (ec23433_2402_1_439 I A C r ℓ) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ) ↦ ec23433_2402_1_1277 I A ec_h0 ec_h2 C n r h ℓ hp

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1324 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r → ∀ (ℓ : Nat), Nat.Prime ℓ → @LE.le.{0} Real Real.instLE (ec23433_2402_1_622 I A C r ℓ) (ec23433_2402_1_439 I A C r ℓ) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ) ↦ ec23433_2402_1_1300 I A ec_h0 ec_h2 C n r h ℓ hp

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1351 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r → ∀ (ℓ : Nat), Nat.Prime ℓ → @LE.le.{0} Real Real.instLE (ec23433_2402_1_622 I A C r ℓ) (ec23433_2402_1_439 I A C r ℓ) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ) ↦ ec23433_2402_1_1324 I A ec_h0 ec_h2 C n r h ℓ hp

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1354 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r → @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Valid I A C u → ∀ (ℓ : Nat), Nat.Prime ℓ → Not (@Dvd.dvd.{0} Int Int.instDvd (@Nat.cast.{0} Int instNatCastInt ℓ) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.z I A C (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData.x I A u))) → ∀ (d : ZMod (ec23433_2402_1_307 I A C ℓ)), @Eq.{1} (ZMod (ec23433_2402_1_307 I A C ℓ)) (ec23433_2402_1_687 I A C u ℓ) (ec23433_2402_1_824 I A C u ℓ d) → @Exists.{1} (OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A → Int) fun (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A → Int) ↦ And (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Labeled I A C ec_h0 ec_h1 ec_h2 a) (And (∀ (i : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A), @Dvd.dvd.{0} Int Int.instDvd (ec23433_2402_1_47 (ec23433_2402_1_13 (@NPow.toPow.{0} Int (@Monoid.toNPow.{0} Int Int.instMonoid))) (ec23433_2402_1_48 ℓ) (ec23433_2402_1_215 I A C)) (ec23433_2402_1_107 (a i) (ec23433_2402_1_1276 I A ec_h0 ec_h1 ec_h2 C u i))) (∀ (i : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A), @LE.le.{0} Real Real.instLE (ec23433_2402_1_41 (ec23433_2402_1_40 (a i))) (ec23433_2402_1_1269 I A C r ℓ))) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (hu : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Valid I A C u) (ℓ : Nat) (hp : Nat.Prime ℓ) (he : Not (@Dvd.dvd.{0} Int Int.instDvd (@Nat.cast.{0} Int instNatCastInt ℓ) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.z I A C (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData.x I A u)))) (d : ZMod (ec23433_2402_1_307 I A C ℓ)) (hd : @Eq.{1} (ZMod (ec23433_2402_1_307 I A C ℓ)) (ec23433_2402_1_687 I A C u ℓ) (ec23433_2402_1_824 I A C u ℓ d)) ↦ @Exists.casesOn.{1} Int (fun (z : Int) ↦ And (@Eq.{1} (ZMod (ec23433_2402_1_1268 I A C ℓ)) (ec23433_2402_1_1267 I A C ℓ z) d) (OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (ec23433_2402_1_440 I A C r ℓ) z)) (fun (x : @Exists.{1} Int fun (z : Int) ↦ And (@Eq.{1} (ZMod (ec23433_2402_1_1268 I A C ℓ)) (ec23433_2402_1_1267 I A C ℓ z) d) (OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (ec23433_2402_1_440 I A C r ℓ) z)) ↦ @Exists.{1} (OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A → Int) fun (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A → Int) ↦ And (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Labeled I A C ec_h0 ec_h1 ec_h2 a) (And (∀ (i : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A), @Dvd.dvd.{0} Int Int.instDvd (ec23433_2402_1_47 (ec23433_2402_1_13 (@NPow.toPow.{0} Int (@Monoid.toNPow.{0} Int Int.instMonoid))) (ec23433_2402_1_48 ℓ) (ec23433_2402_1_215 I A C)) (ec23433_2402_1_107 (a i) (ec23433_2402_1_1276 I A ec_h0 ec_h1 ec_h2 C u i))) (∀ (i : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A), @LE.le.{0} Real Real.instLE (ec23433_2402_1_41 (ec23433_2402_1_40 (a i))) (ec23433_2402_1_1269 I A C r ℓ)))) (ec23433_2402_1_1173 I A ec_h0 ec_h2 C n r h ℓ hp d) fun (c : Int) (h_1 : And (@Eq.{1} (ZMod (ec23433_2402_1_1268 I A C ℓ)) (ec23433_2402_1_1267 I A C ℓ c) d) (OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (ec23433_2402_1_440 I A C r ℓ) c)) ↦ @And.casesOn.{0} (@Eq.{1} (ZMod (ec23433_2402_1_1290 I A C ℓ)) (ec23433_2402_1_1284 I A C ℓ c) d) (OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (ec23433_2402_1_440 I A C r ℓ) c) (fun (x : And (@Eq.{1} (ZMod (ec23433_2402_1_1290 I A C ℓ)) (ec23433_2402_1_1284 I A C ℓ c) d) (OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (ec23433_2402_1_440 I A C r ℓ) c)) ↦ @Exists.{1} (OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A → Int) fun (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A → Int) ↦ And (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Labeled I A C ec_h0 ec_h1 ec_h2 a) (And (∀ (i : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A), @Dvd.dvd.{0} Int Int.instDvd (ec23433_2402_1_47 (ec23433_2402_1_13 (@NPow.toPow.{0} Int (@Monoid.toNPow.{0} Int Int.instMonoid))) (ec23433_2402_1_48 ℓ) (ec23433_2402_1_215 I A C)) (ec23433_2402_1_107 (a i) (ec23433_2402_1_1299 I A ec_h0 ec_h1 ec_h2 C u i))) (∀ (i : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A), @LE.le.{0} Real Real.instLE (ec23433_2402_1_41 (ec23433_2402_1_40 (a i))) (ec23433_2402_1_1292 I A C r ℓ)))) h_1 fun (hc : @Eq.{1} (ZMod (ec23433_2402_1_1290 I A C ℓ)) (ec23433_2402_1_1284 I A C ℓ c) d) (bc : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (ec23433_2402_1_440 I A C r ℓ) c) ↦ @Exists.intro.{1} (OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A → Int) (fun (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A → Int) ↦ And (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Labeled I A C ec_h0 ec_h1 ec_h2 a) (And (∀ (i : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A), @Dvd.dvd.{0} Int Int.instDvd (ec23433_2402_1_47 (ec23433_2402_1_13 (@NPow.toPow.{0} Int (@Monoid.toNPow.{0} Int Int.instMonoid))) (ec23433_2402_1_48 ℓ) (ec23433_2402_1_215 I A C)) (ec23433_2402_1_107 (a i) (ec23433_2402_1_1323 I A ec_h0 ec_h1 ec_h2 C u i))) (∀ (i : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A), @LE.le.{0} Real Real.instLE (ec23433_2402_1_41 (ec23433_2402_1_40 (a i))) (ec23433_2402_1_1319 I A C r ℓ)))) (ec23433_2402_1_1328 I A ec_h0 ec_h1 ec_h2 C n r u h ℓ hp c) (@And.intro (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Labeled I A C ec_h0 ec_h1 ec_h2 (ec23433_2402_1_1328 I A ec_h0 ec_h1 ec_h2 C n r u h ℓ hp c)) (And (∀ (i : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A), @Dvd.dvd.{0} Int Int.instDvd (ec23433_2402_1_47 (ec23433_2402_1_13 (@NPow.toPow.{0} Int (@Monoid.toNPow.{0} Int Int.instMonoid))) (ec23433_2402_1_48 ℓ) (ec23433_2402_1_215 I A C)) (ec23433_2402_1_107 (ec23433_2402_1_1328 I A ec_h0 ec_h1 ec_h2 C n r u h ℓ hp c i) (ec23433_2402_1_1323 I A ec_h0 ec_h1 ec_h2 C u i))) (∀ (i : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A), @LE.le.{0} Real Real.instLE (ec23433_2402_1_41 (ec23433_2402_1_40 (ec23433_2402_1_1328 I A ec_h0 ec_h1 ec_h2 C n r u h ℓ hp c i))) (ec23433_2402_1_1319 I A C r ℓ))) (@Exists.intro.{1} (OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (fun (u_1 : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ And (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Valid I A C u_1) (@Eq.{1} (OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A → Int) (ec23433_2402_1_1328 I A ec_h0 ec_h1 ec_h2 C n r u h ℓ hp c) (ec23433_2402_1_1296 I A ec_h0 ec_h1 ec_h2 C u_1))) (ec23433_2402_1_1327 I A ec_h0 ec_h2 C n r u h ℓ hp c) (@And.intro (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Valid I A C (ec23433_2402_1_1327 I A ec_h0 ec_h2 C n r u h ℓ hp c)) (@Eq.{1} (OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A → Int) (ec23433_2402_1_1328 I A ec_h0 ec_h1 ec_h2 C n r u h ℓ hp c) (ec23433_2402_1_1328 I A ec_h0 ec_h1 ec_h2 C n r u h ℓ hp c)) (ec23433_2402_1_1329 I A ec_h0 ec_h2 C n r u h ℓ hp he c) (@rfl.{1} (OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A → Int) (ec23433_2402_1_1328 I A ec_h0 ec_h1 ec_h2 C n r u h ℓ hp c)))) (@And.intro (∀ (i : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A), @Dvd.dvd.{0} Int Int.instDvd (ec23433_2402_1_47 (ec23433_2402_1_13 (@NPow.toPow.{0} Int (@Monoid.toNPow.{0} Int Int.instMonoid))) (ec23433_2402_1_48 ℓ) (ec23433_2402_1_215 I A C)) (ec23433_2402_1_107 (ec23433_2402_1_1328 I A ec_h0 ec_h1 ec_h2 C n r u h ℓ hp c i) (ec23433_2402_1_1323 I A ec_h0 ec_h1 ec_h2 C u i))) (∀ (i : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A), @LE.le.{0} Real Real.instLE (ec23433_2402_1_41 (ec23433_2402_1_40 (ec23433_2402_1_1328 I A ec_h0 ec_h1 ec_h2 C n r u h ℓ hp c i))) (ec23433_2402_1_1319 I A C r ℓ)) (fun (i : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A) ↦ @Eq.mpr.{0} (@Dvd.dvd.{0} Int Int.instDvd (ec23433_2402_1_47 (ec23433_2402_1_13 (@NPow.toPow.{0} Int (@Monoid.toNPow.{0} Int Int.instMonoid))) (ec23433_2402_1_48 ℓ) (ec23433_2402_1_215 I A C)) (ec23433_2402_1_1346 I A ec_h0 ec_h1 ec_h2 C n r u h ℓ hp c i)) (@Dvd.dvd.{0} Int Int.instDvd (ec23433_2402_1_1336 I A C ℓ) (ec23433_2402_1_1346 I A ec_h0 ec_h1 ec_h2 C n r u h ℓ hp c i)) ((by (try delta Int.instMonoid instNatCastInt); exact (@ec23433_2402_1_29 (ec23433_2402_1_1334 I A C ℓ) (ec23433_2402_1_1336 I A C ℓ) (fun (_a : Int) ↦ @Dvd.dvd.{0} Int Int.instDvd _a (ec23433_2402_1_1346 I A ec_h0 ec_h1 ec_h2 C n r u h ℓ hp c i)) (@Eq.symm.{1} Int (ec23433_2402_1_1336 I A C ℓ) (ec23433_2402_1_1334 I A C ℓ) (ec23433_2402_1_243 I A C ℓ))))) (@Eq.mpr.{0} (@Dvd.dvd.{0} Int Int.instDvd (ec23433_2402_1_1336 I A C ℓ) (ec23433_2402_1_1346 I A ec_h0 ec_h1 ec_h2 C n r u h ℓ hp c i)) (@Eq.{1} (ZMod (ec23433_2402_1_1331 I A C ℓ)) (ec23433_2402_1_1347 I A ec_h0 ec_h1 ec_h2 C n r u h ℓ hp c i) (ec23433_2402_1_1335 I A C ℓ)) ((by (try delta AddMonoidWithOne.toNatCast AddCommMonoidWithOne.toAddMonoidWithOne NonAssocSemiring.toAddCommMonoidWithOne Semiring.toNonAssocSemiring Int.instSemiring); exact (@ec23433_2402_1_35 (@Dvd.dvd.{0} Int Int.instDvd (ec23433_2402_1_338 I A C ℓ) (ec23433_2402_1_1346 I A ec_h0 ec_h1 ec_h2 C n r u h ℓ hp c i)) (@Eq.{1} (ZMod (ec23433_2402_1_1331 I A C ℓ)) (ec23433_2402_1_1347 I A ec_h0 ec_h1 ec_h2 C n r u h ℓ hp c i) (ec23433_2402_1_1335 I A C ℓ)) (fun (_a : Prop) ↦ _a) (@Eq.symm.{1} Prop (@Eq.{1} (ZMod (ec23433_2402_1_1331 I A C ℓ)) (ec23433_2402_1_1347 I A ec_h0 ec_h1 ec_h2 C n r u h ℓ hp c i) (ec23433_2402_1_1335 I A C ℓ)) (@Dvd.dvd.{0} Int Int.instDvd (ec23433_2402_1_338 I A C ℓ) (ec23433_2402_1_1346 I A ec_h0 ec_h1 ec_h2 C n r u h ℓ hp c i)) (@propext (@Eq.{1} (ZMod (ec23433_2402_1_1331 I A C ℓ)) (ec23433_2402_1_1347 I A ec_h0 ec_h1 ec_h2 C n r u h ℓ hp c i) (ec23433_2402_1_1335 I A C ℓ)) (@Dvd.dvd.{0} Int Int.instDvd (ec23433_2402_1_338 I A C ℓ) (ec23433_2402_1_1346 I A ec_h0 ec_h1 ec_h2 C n r u h ℓ hp c i)) (ZMod.intCast_zmod_eq_zero_iff_dvd (ec23433_2402_1_1346 I A ec_h0 ec_h1 ec_h2 C n r u h ℓ hp c i) (ec23433_2402_1_1331 I A C ℓ))))))) (@Eq.mpr.{0} (@Eq.{1} (ZMod (ec23433_2402_1_1331 I A C ℓ)) (ec23433_2402_1_1347 I A ec_h0 ec_h1 ec_h2 C n r u h ℓ hp c i) (ec23433_2402_1_1335 I A C ℓ)) (@Eq.{1} (ZMod (ec23433_2402_1_1331 I A C ℓ)) (ec23433_2402_1_1348 I A ec_h0 ec_h1 ec_h2 C n r u h ℓ hp c i) (ec23433_2402_1_1335 I A C ℓ)) (@id.{0} (@Eq.{1} Prop (@Eq.{1} (ZMod (ec23433_2402_1_1331 I A C ℓ)) (ec23433_2402_1_1347 I A ec_h0 ec_h1 ec_h2 C n r u h ℓ hp c i) (ec23433_2402_1_1335 I A C ℓ)) (@Eq.{1} (ZMod (ec23433_2402_1_1331 I A C ℓ)) (ec23433_2402_1_1348 I A ec_h0 ec_h1 ec_h2 C n r u h ℓ hp c i) (ec23433_2402_1_1335 I A C ℓ))) (@ec23433_2402_1_1333 I A C ℓ (ec23433_2402_1_1347 I A ec_h0 ec_h1 ec_h2 C n r u h ℓ hp c i) (ec23433_2402_1_1348 I A ec_h0 ec_h1 ec_h2 C n r u h ℓ hp c i) (fun (_a : ZMod (ec23433_2402_1_1331 I A C ℓ)) ↦ @Eq.{1} (ZMod (ec23433_2402_1_1331 I A C ℓ)) _a (ec23433_2402_1_1335 I A C ℓ)) (@Int.cast_sub.{0} (ZMod (ec23433_2402_1_1331 I A C ℓ)) (ec23433_2402_1_609 I A C ℓ) (ec23433_2402_1_1344 I A ec_h0 ec_h1 ec_h2 C n r u h ℓ hp c i) (ec23433_2402_1_1341 I A ec_h0 ec_h1 ec_h2 C u i)))) (@Eq.mpr.{0} (@Eq.{1} (ZMod (ec23433_2402_1_1331 I A C ℓ)) (ec23433_2402_1_1348 I A ec_h0 ec_h1 ec_h2 C n r u h ℓ hp c i) (ec23433_2402_1_1335 I A C ℓ)) (@Eq.{1} (ZMod (ec23433_2402_1_1331 I A C ℓ)) (ec23433_2402_1_1345 I A ec_h0 ec_h1 ec_h2 C n r u h ℓ hp c i) (ec23433_2402_1_1343 I A ec_h0 ec_h1 ec_h2 C u ℓ i)) ((by (try delta MulZeroClass.toZero instMulZeroClassOfSemiring CommSemiring.toSemiring CommRing.toCommSemiring); exact (@ec23433_2402_1_35 (@Eq.{1} (ZMod (ec23433_2402_1_1331 I A C ℓ)) (ec23433_2402_1_1348 I A ec_h0 ec_h1 ec_h2 C n r u h ℓ hp c i) (ec23433_2402_1_752 I A C ℓ)) (@Eq.{1} (ZMod (ec23433_2402_1_1331 I A C ℓ)) (ec23433_2402_1_1345 I A ec_h0 ec_h1 ec_h2 C n r u h ℓ hp c i) (ec23433_2402_1_1343 I A ec_h0 ec_h1 ec_h2 C u ℓ i)) (fun (_a : Prop) ↦ _a) (@propext (@Eq.{1} (ZMod (ec23433_2402_1_1331 I A C ℓ)) (ec23433_2402_1_1348 I A ec_h0 ec_h1 ec_h2 C n r u h ℓ hp c i) (ec23433_2402_1_752 I A C ℓ)) (@Eq.{1} (ZMod (ec23433_2402_1_1331 I A C ℓ)) (ec23433_2402_1_1345 I A ec_h0 ec_h1 ec_h2 C n r u h ℓ hp c i) (ec23433_2402_1_1343 I A ec_h0 ec_h1 ec_h2 C u ℓ i)) (@sub_eq_zero.{0} (ZMod (ec23433_2402_1_1331 I A C ℓ)) (ec23433_2402_1_1330 I A C ℓ) (ec23433_2402_1_1345 I A ec_h0 ec_h1 ec_h2 C n r u h ℓ hp c i) (ec23433_2402_1_1343 I A ec_h0 ec_h1 ec_h2 C u ℓ i)))))) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.lab_congr I A ec_h0 ec_h1 ec_h2 C (ZMod (ec23433_2402_1_1331 I A C ℓ)) (ec23433_2402_1_309 I A C ℓ) (ec23433_2402_1_1327 I A ec_h0 ec_h2 C n r u h ℓ hp c) u (ec23433_2402_1_1329 I A ec_h0 ec_h2 C n r u h ℓ hp he c) hu (ec23433_2402_1_1251 I A ec_h0 ec_h2 C n r u h ℓ hp he) (ec23433_2402_1_1236 I A ec_h0 ec_h2 C n r u h ℓ hp) (@Eq.mpr.{0} (@Eq.{1} (ZMod (ec23433_2402_1_1331 I A C ℓ)) (ec23433_2402_1_1342 I A ec_h0 ec_h2 C n r u h ℓ hp c) (ec23433_2402_1_1338 I A C u ℓ)) (@Eq.{1} (ZMod (ec23433_2402_1_1331 I A C ℓ)) (ec23433_2402_1_1342 I A ec_h0 ec_h2 C n r u h ℓ hp c) (ec23433_2402_1_1339 I A C u ℓ d)) (@id.{0} (@Eq.{1} Prop (@Eq.{1} (ZMod (ec23433_2402_1_1331 I A C ℓ)) (ec23433_2402_1_1342 I A ec_h0 ec_h2 C n r u h ℓ hp c) (ec23433_2402_1_1338 I A C u ℓ)) (@Eq.{1} (ZMod (ec23433_2402_1_1331 I A C ℓ)) (ec23433_2402_1_1342 I A ec_h0 ec_h2 C n r u h ℓ hp c) (ec23433_2402_1_1339 I A C u ℓ d))) (@ec23433_2402_1_1333 I A C ℓ (ec23433_2402_1_1338 I A C u ℓ) (ec23433_2402_1_1339 I A C u ℓ d) (fun (_a : ZMod (ec23433_2402_1_1331 I A C ℓ)) ↦ @Eq.{1} (ZMod (ec23433_2402_1_1331 I A C ℓ)) (ec23433_2402_1_1342 I A ec_h0 ec_h2 C n r u h ℓ hp c) _a) hd)) (@of_eq_true (@Eq.{1} (ZMod (ec23433_2402_1_1331 I A C ℓ)) (ec23433_2402_1_1342 I A ec_h0 ec_h2 C n r u h ℓ hp c) (ec23433_2402_1_1339 I A C u ℓ d)) (@Eq.trans.{1} Prop (@Eq.{1} (ZMod (ec23433_2402_1_1331 I A C ℓ)) (ec23433_2402_1_1342 I A ec_h0 ec_h2 C n r u h ℓ hp c) (ec23433_2402_1_1339 I A C u ℓ d)) (@Eq.{1} (ZMod (ec23433_2402_1_1331 I A C ℓ)) (ec23433_2402_1_1340 I A C u ℓ d) (ec23433_2402_1_1339 I A C u ℓ d)) True (@ec23433_2402_1_336 I A C ℓ (@Eq.{1} (ZMod (ec23433_2402_1_1331 I A C ℓ)) (ec23433_2402_1_1342 I A ec_h0 ec_h2 C n r u h ℓ hp c)) (@Eq.{1} (ZMod (ec23433_2402_1_1331 I A C ℓ)) (ec23433_2402_1_1340 I A C u ℓ d)) (@ec23433_2402_1_543 I A C ℓ (ec23433_2402_1_1342 I A ec_h0 ec_h2 C n r u h ℓ hp c) (ec23433_2402_1_1340 I A C u ℓ d) (@Eq.{1} (ZMod (ec23433_2402_1_1331 I A C ℓ))) (@ec23433_2402_1_311 I A C ℓ (ec23433_2402_1_1285 I A C ℓ (ec23433_2402_1_1326 I A ec_h0 ec_h2 C n r u h ℓ hp c)) (ec23433_2402_1_1212 I A ec_h0 ec_h2 C n r u h ℓ hp (ec23433_2402_1_1337 I A C ℓ c)) (ec23433_2402_1_1340 I A C u ℓ d) (ec23433_2402_1_1196 I A ec_h0 ec_h2 C n r u h ℓ hp c) (@ec23433_2402_1_1220 I A ec_h0 ec_h2 C n r u h ℓ hp (ec23433_2402_1_1337 I A C ℓ c) d (ec23433_2402_1_1247 I A ec_h0 ec_h2 C n r u h ℓ hp) hc))) (ec23433_2402_1_1339 I A C u ℓ d)) (ec23433_2402_1_325 I A C ℓ (ec23433_2402_1_1340 I A C u ℓ d))))) (ec23433_2402_1_1233 I A ec_h0 ec_h2 C n r u h ℓ hp) i))))) fun (i : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short.abs_le (ec23433_2402_1_1349 I A C r ℓ) (ec23433_2402_1_1352 I A ec_h0 ec_h1 ec_h2 C n r u h ℓ hp c i) (@And.right (OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (ec23433_2402_1_1349 I A C r ℓ) (ec23433_2402_1_1305 I A ec_h0 ec_h2 C n r u h ℓ hp c)) (∀ (i : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A), OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (ec23433_2402_1_1349 I A C r ℓ) (ec23433_2402_1_1352 I A ec_h0 ec_h1 ec_h2 C n r u h ℓ hp c i)) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.short_label (ec23433_2402_1_192 r ℓ) n I ec_h0 A ec_h2 C (ec23433_2402_1_654 I A ec_h0 ec_h2 C n r h ℓ hp) ec_h1 (ec23433_2402_1_1327 I A ec_h0 ec_h2 C n r u h ℓ hp c) (ec23433_2402_1_1230 I A ec_h0 ec_h2 C n r u h ℓ hp) (@ec23433_2402_1_1350 I A C r ℓ (ec23433_2402_1_1326 I A ec_h0 ec_h2 C n r u h ℓ hp c) (@ec23433_2402_1_1195 I A ec_h0 ec_h2 C n r u h ℓ hp c (ec23433_2402_1_1239 I A ec_h0 ec_h2 C n r u h ℓ hp) bc) (ec23433_2402_1_1351 I A ec_h0 ec_h2 C n r h ℓ hp)) (fun (a : A) (i : I) ↦ @ec23433_2402_1_1350 I A C r ℓ (ec23433_2402_1_100 (ec23433_2402_1_1353 I A ec_h0 ec_h2 C n r u h ℓ hp a i) c) (@ec23433_2402_1_596 I A C r ℓ (ec23433_2402_1_1353 I A ec_h0 ec_h2 C n r u h ℓ hp a i) c (ec23433_2402_1_1240 I A ec_h0 ec_h2 C n r u h ℓ hp a i) bc) (ec23433_2402_1_1351 I A ec_h0 ec_h2 C n r h ℓ hp)) (ec23433_2402_1_1244 I A ec_h0 ec_h2 C n r u h ℓ hp)) i)))

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
/-- Small-label lift, with size dependent on polynomial height parameter r
and on ℓ but not directly on u. -/
theorem lift (h : C.Bounds n r) (hu : C.Valid u)
    (ℓ : ℕ) (hp : ℓ.Prime) (he : ¬ (ℓ : ℤ) ∣ C.z u.x) :
    ∃ a, C.Labeled a ∧ (∀ i, (ℓ : ℤ) ^ s ∣ a i - C.label u i) ∧
      ∀ i, |(a i : ℝ)| ≤ exp (M ^ 20 * (log ℓ + r)) := by
  exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Exists.casesOn (ZMod (ec23433_2402_1_307 I A C ℓ)) (fun (c : ZMod (ec23433_2402_1_307 I A C ℓ)) ↦ @Eq (ZMod (ec23433_2402_1_307 I A C ℓ)) (ec23433_2402_1_687 I A C u ℓ) (ec23433_2402_1_824 I A C u ℓ c)) (fun (x : @Dvd.dvd (ZMod (ec23433_2402_1_307 I A C ℓ)) (@semigroupDvd (ZMod (ec23433_2402_1_307 I A C ℓ)) (ec23433_2402_1_680 I A C ℓ)) (ec23433_2402_1_692 I A C u ℓ) (ec23433_2402_1_687 I A C u ℓ)) ↦ @Exists (OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A → Int) fun (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A → Int) ↦ And (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Labeled I A C ec_h0 ec_h1 ec_h2 a) (And (∀ (i : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A), @Dvd.dvd Int Int.instDvd (ec23433_2402_1_47 (ec23433_2402_1_13 (@NPow.toPow Int (@Monoid.toNPow Int Int.instMonoid))) (ec23433_2402_1_48 ℓ) (ec23433_2402_1_215 I A C)) (ec23433_2402_1_107 (a i) (ec23433_2402_1_115 I A ec_h0 ec_h1 ec_h2 C u i))) (∀ (i : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A), @LE.le Real Real.instLE (ec23433_2402_1_41 (ec23433_2402_1_40 (a i))) (ec23433_2402_1_448 I A C r ℓ)))) (@IsUnit.dvd (ZMod (ec23433_2402_1_307 I A C ℓ)) (ec23433_2402_1_659 I A C ℓ) (ec23433_2402_1_687 I A C u ℓ) (ec23433_2402_1_692 I A C u ℓ) (ec23433_2402_1_865 I A C u ℓ hp he)) (ec23433_2402_1_1354 I A ec_h0 ec_h1 ec_h2 C n r u h hu ℓ hp he)))

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_ChartBound
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0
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

@[reducible] noncomputable def ec97860_945_1_18 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1040) ec97860_945_1_12

@[reducible] noncomputable def ec97860_945_1_36 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1040) ec97860_945_1_18

@[reducible] noncomputable def ec97860_945_1_48 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1040) ec97860_945_1_36

@[reducible] noncomputable def ec97860_945_1_82 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2596465346753247938176445455728640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2596465346753247938176445455728640) ec97860_945_1_0) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2596465346753247938176445455728640) ec97860_945_1_0 n ec97860_945_1_65

@[reducible] noncomputable def ec97860_945_1_95 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1040) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1040) ec97860_945_1_12) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1040) ec97860_945_1_12 ec97860_945_1_46 ec97860_945_1_66

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] {C : Frame I A}

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_84 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Nat :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.T I A C

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_86 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Nat :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.m I A C

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_90 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → A → I → Int :=
  fun (I A : Type) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData.y I A u

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_91 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → @MvPolynomial.{0, 0} I Int Int.instCommSemiring :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Z I A C

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_93 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → I → Int :=
  fun (I A : Type) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData.x I A u

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_95 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → A → I → @MvPolynomial.{0, 0} I Int Int.instCommSemiring :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.N I A C

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_189 :
    (I A : Type) → Fintype.{0} I → DecidableEq.{1} I → Fintype.{0} A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A → Int :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.label I A C ec_h0 ec_h1 ec_h2

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_204 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_30 (ec97860_2686_1_86 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_241 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → @RingHom.{0, 0} (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) Int (@AddMonoidAlgebra.nonAssocSemiring.{0, 0} Int (@Finsupp.{0, 0} I Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} Int Int.instCommSemiring) (@Finsupp.instAddZeroClass.{0, 0} I Nat (@AddMonoid.toAddZeroClass.{0} Nat Nat.instAddMonoid))) (@Semiring.toNonAssocSemiring.{0} Int (@CommSemiring.toSemiring.{0} Int Int.instCommSemiring)) :=
  fun (I A : Type) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ @MvPolynomial.eval.{0, 0} Int I Int.instCommSemiring (ec97860_2686_1_93 I A u)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_289 :
    (I A : Type) → Fintype.{0} I → DecidableEq.{1} I → Fintype.{0} A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A → Int :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec97860_2686_1_189 I A ec_h0 ec_h1 ec_h2 C u

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_300 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → Int :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.z I A C (ec97860_2686_1_93 I A u)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_349 :
    (I A : Type) → Fintype.{0} I → Fintype.{0} A → Nat :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ @Fintype.card.{0} (OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A) (ec97860_2686_1_134 I A ec_h0 ec_h2)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_396 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec97860_2686_1_204 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_419 :
    ∀ (H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Target I A ec_h0 ec_h1 ec_h2 C H u → @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Valid I A C u :=
  fun (H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (t : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Target I A ec_h0 ec_h1 ec_h2 C H u) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Target.valid I A ec_h0 ec_h1 ec_h2 C H u t

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_420 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real (@Nat.cast.{0} Real Real.instNatCast (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (ec97860_2686_1_86 I A C) ec97860_2686_1_150)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Nat.cast.{0} Real Real.instNatCast (ec97860_2686_1_86 I A C)) (@Nat.cast.{0} Real Real.instNatCast ec97860_2686_1_150)) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_add (ec97860_2686_1_86 I A C) ec97860_2686_1_150

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_421 :
    (I A : Type) → Fintype.{0} I → DecidableEq.{1} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → (I → @MvPolynomial.{0, 0} I Int (@CommRing.toCommSemiring.{0} Int Int.instCommRing)) → @MvPolynomial.{0, 0} I Int (@CommRing.toCommSemiring.{0} Int Int.instCommRing) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Vojta.Geometry.Jacobian.clearedJacobian I Int ec_h0 ec_h1 Int.instCommRing (ec97860_2686_1_91 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_454 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 20) (ec97860_2686_1_396 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_490 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) (ec97860_2686_1_396 I A C)

end

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts
end


