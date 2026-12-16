-- Prove2me | Definitions.hex_3d.hex_9d.Def_OAIQ844VE232
-- name    : OAIQ844VE232
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T18:53:53.823148+00:00
-- url     : https://prove2.me/theorems/3d9d5c65-91b1-5233-b8a2-283efa68fcc0
-- title:
--   Definitions bundle OAIQ844VE232 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 343 declarations of OpenAI's Lean: 28 definitions and 315 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1266`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1387`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1478`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1524`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1538`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1609`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1618`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1669`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1763`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_2305`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_2306`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_2371`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_2375`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_2579`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_2621`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_2648`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_2664`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_2671`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_2705`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_2735`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_2844`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_2888`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_3343`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_3429`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_3539`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_3923`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_945_1_0`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_945_1_12`.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_ArchimedeanGain`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ArchimedeanGain.lean), [`EffectiveVojta_Jacobian_ChartBound`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ChartBound.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE217`, `OAIQ844VE218`, `OAIQ844VE219`, `OAIQ844VE220`, `OAIQ844VE221` and `OAIQ844VE222` of this split.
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
import Definitions.hex_37.hex_fd.Def_OAIQ844VE217
import Definitions.hex_e6.hex_9d.Def_OAIQ844VE218
import Definitions.hex_f9.hex_55.Def_OAIQ844VE219
import Definitions.hex_30.hex_65.Def_OAIQ844VE220
import Definitions.hex_02.hex_fb.Def_OAIQ844VE221
import Definitions.hex_3f.hex_a1.Def_OAIQ844VE222

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_ArchimedeanGain
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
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
@[reducible] noncomputable def ec1702_3440_1_1266 :
    Nat :=
  ec1702_3440_1_1230 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1387 :
    Nat :=
  ec1702_3440_1_1230 ec1702_3440_1_241

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1478 :
    Nat :=
  ec1702_3440_1_1230 ec1702_3440_1_378

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1524 :
    Nat :=
  ec1702_3440_1_1230 ec1702_3440_1_583

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1538 :
    Nat :=
  Nat.mul (nat_lit 4) ec1702_3440_1_1478

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1609 :
    Nat :=
  ec1702_3440_1_1230 ec1702_3440_1_743

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1618 :
    Nat :=
  Nat.mul (nat_lit 2) ec1702_3440_1_1524

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1669 :
    Nat :=
  ec1702_3440_1_1230 ec1702_3440_1_1015

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1763 :
    Nat :=
  ec1702_3440_1_1230 ec1702_3440_1_1077

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2305 :
    Nat :=
  Nat.add ec1702_3440_1_1387 ec1702_3440_1_1535

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2306 :
    Nat :=
  Nat.add ec1702_3440_1_1266 ec1702_3440_1_1679

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2371 :
    Nat :=
  ec1702_3440_1_147 ec1702_3440_1_2306

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2375 :
    Nat :=
  ec1702_3440_1_147 ec1702_3440_1_2305

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2579 :
    Nat :=
  Nat.add ec1702_3440_1_1669 ec1702_3440_1_1517

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2621 :
    Nat :=
  Nat.add ec1702_3440_1_1538 ec1702_3440_1_1758

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2648 :
    Nat :=
  ec1702_3440_1_147 ec1702_3440_1_2579

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2664 :
    Nat :=
  Nat.add ec1702_3440_1_1618 ec1702_3440_1_1758

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2671 :
    Nat :=
  Nat.add ec1702_3440_1_1763 ec1702_3440_1_1592

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2705 :
    Nat :=
  ec1702_3440_1_1960 ec1702_3440_1_1463

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2735 :
    Nat :=
  ec1702_3440_1_147 ec1702_3440_1_2671

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2844 :
    Nat :=
  Nat.add ec1702_3440_1_1609 ec1702_3440_1_2005

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2888 :
    Nat :=
  ec1702_3440_1_147 ec1702_3440_1_2844

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3343 :
    Nat :=
  Nat.add ec1702_3440_1_2375 ec1702_3440_1_2621

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3429 :
    Nat :=
  Nat.add ec1702_3440_1_2664 ec1702_3440_1_2648

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3539 :
    Nat :=
  Nat.add ec1702_3440_1_2735 ec1702_3440_1_2888

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3923 :
    Nat :=
  Nat.add ec1702_3440_1_3429 ec1702_3440_1_3539

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4510 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec1702_3440_1_331 I A C) ec1702_3440_1_212) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_1240 I A C (ec1702_3440_1_4505 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4523 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec1702_3440_1_1429 I A C) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_2274 I A C (ec1702_3440_1_4510 I A ec_h0 ec_h2 C n H h) (ec1702_3440_1_2567 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4527 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 72) ec1702_3440_1_1168 (ec1702_3440_1_4146 I A ec_h0 C)) (ec1702_3440_1_2618 I A ec_h0 C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_1168 ec1702_3440_1_1077) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec1702_3440_1_4167 I A ec_h0 C ec1702_3440_1_1077 (ec1702_3440_1_2618 I A ec_h0 C) (ec1702_3440_1_4052 I A ec_h0 C) (ec1702_3440_1_4169 I A ec_h0 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4690 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec1702_3440_1_1268 I A C) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_526 (ec1702_3440_1_2318 I A C) ec1702_3440_1_2723 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec1702_3440_1_1268 I A C) (nat_lit 0) ec1702_3440_1_546 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec1702_3440_1_2586 I A C)) (ec1702_3440_1_2591 I A C (nat_lit 1) (ec1702_3440_1_1268 I A C) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec1702_3440_1_3913 I A C)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec1702_3440_1_2623 I A C ec1702_3440_1_981 ec1702_3440_1_2308 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec1702_3440_1_2586 I A C) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec1702_3440_1_331 I A C) (nat_lit 0) ec1702_3440_1_816 (ec1702_3440_1_2613 I A C) (ec1702_3440_1_2592 I A C ec1702_3440_1_96 (ec1702_3440_1_331 I A C) (ec1702_3440_1_1415 I A C) (ec1702_3440_1_3650 I A C)) (ec1702_3440_1_4505 I A ec_h0 ec_h2 C n H h)) (ec1702_3440_1_2623 I A C ec1702_3440_1_1115 ec1702_3440_1_1784 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec1702_3440_1_2586 I A C) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec1702_3440_1_466 (nat_lit 0) ec1702_3440_1_933 (ec1702_3440_1_2613 I A C) (ec1702_3440_1_2592 I A C ec1702_3440_1_214 ec1702_3440_1_466 (ec1702_3440_1_1835 I A C) (ec1702_3440_1_2583 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec1702_3440_1_466 ec1702_3440_1_2440)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec1702_3440_1_2586 I A C) (ec1702_3440_1_1144 I A C) (ec1702_3440_1_1268 I A C) ec1702_3440_1_1479 ec1702_3440_1_520 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec1702_3440_1_2586 I A C) (ec1702_3440_1_331 I A C) ec1702_3440_1_466 ec1702_3440_1_683 ec1702_3440_1_989 (ec1702_3440_1_2591 I A C ec1702_3440_1_96 (ec1702_3440_1_331 I A C) (ec1702_3440_1_1415 I A C) (ec1702_3440_1_3650 I A C)) (ec1702_3440_1_2591 I A C ec1702_3440_1_214 ec1702_3440_1_466 (ec1702_3440_1_1835 I A C) (ec1702_3440_1_2583 I A C))) (ec1702_3440_1_2592 I A C (nat_lit 1) (ec1702_3440_1_1268 I A C) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec1702_3440_1_3913 I A C)) (ec1702_3440_1_644 I A C))))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4696 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → @LE.le.{0} Real Real.instLE (ec1702_3440_1_560 I A C) (ec1702_3440_1_1582 I A C n) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_4412 I A C n (ec1702_3440_1_4505 I A ec_h0 ec_h2 C n H h) (ec1702_3440_1_556 (ec1702_3440_1_1897 n) (Nat.add ec1702_3440_1_1480 ec1702_3440_1_1832) ec1702_3440_1_478 (ec1702_3440_1_1037 n) ec1702_3440_1_693 ec1702_3440_1_744 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec1702_3440_1_2181 n) ec1702_3440_1_306 ec1702_3440_1_512 (nat_lit 11) (ec1702_3440_1_2196 n (nat_lit 1) ec1702_3440_1_306 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 52)) (ec1702_3440_1_3777 n))) (ec1702_3440_1_2195 n ec1702_3440_1_43 (ec1702_3440_1_1037 n) ec1702_3440_1_738 (ec1702_3440_1_3470 n)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec1702_3440_1_2181 n) ec1702_3440_1_1480 ec1702_3440_1_1832 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec1702_3440_1_2181 n) ec1702_3440_1_446 n ec1702_3440_1_762 ec1702_3440_1_979 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec1702_3440_1_2181 n) ec1702_3440_1_306 ec1702_3440_1_530 (nat_lit 10) (ec1702_3440_1_3905 n)) (ec1702_3440_1_2196 n ec1702_3440_1_270 n (ec1702_3440_1_1653 n) (ec1702_3440_1_2180 n)) (ec1702_3440_1_3160 I A ec_h0 ec_h2 C n H h)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec1702_3440_1_2181 n) (ec1702_3440_1_444 n) (ec1702_3440_1_1037 n) ec1702_3440_1_1367 ec1702_3440_1_794 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec1702_3440_1_2181 n) n ec1702_3440_1_306 ec1702_3440_1_924 ec1702_3440_1_530 (ec1702_3440_1_2195 n ec1702_3440_1_270 n (ec1702_3440_1_1653 n) (ec1702_3440_1_2180 n)) (ec1702_3440_1_3905 n)) (ec1702_3440_1_2196 n ec1702_3440_1_43 (ec1702_3440_1_1037 n) ec1702_3440_1_738 (ec1702_3440_1_3470 n)) (ec1702_3440_1_459 n))))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4706 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec1702_3440_1_1628 I ec_h0) (ec1702_3440_1_1412 I A C)) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ (ec1702_3440_1_2449 I A ec_h0 C).1 (ec1702_3440_1_526 (ec1702_3440_1_2863 I ec_h0) (ec1702_3440_1_1145 ec1702_3440_1_2270) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec1702_3440_1_1628 I ec_h0) (nat_lit 0) ec1702_3440_1_546 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec1702_3440_1_2977 I ec_h0)) (ec1702_3440_1_2985 I ec_h0 (nat_lit 1) (ec1702_3440_1_1628 I ec_h0) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec1702_3440_1_4100 I ec_h0)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec1702_3440_1_2993 I ec_h0 ec1702_3440_1_1115 ec1702_3440_1_2270 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec1702_3440_1_2977 I ec_h0) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec1702_3440_1_466 (nat_lit 0) ec1702_3440_1_933 (ec1702_3440_1_2998 I ec_h0) (ec1702_3440_1_2976 I ec_h0 ec1702_3440_1_214 ec1702_3440_1_466 (ec1702_3440_1_2539 I ec_h0) (ec1702_3440_1_2974 I ec_h0)) ec1702_3440_1_2440) (ec1702_3440_1_2993 I ec_h0 ec1702_3440_1_981 ec1702_3440_1_1811 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec1702_3440_1_2977 I ec_h0) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec1702_3440_1_1227 I ec_h0) (nat_lit 0) ec1702_3440_1_816 (ec1702_3440_1_2998 I ec_h0) (ec1702_3440_1_2976 I ec_h0 ec1702_3440_1_96 (ec1702_3440_1_1227 I ec_h0) (ec1702_3440_1_1790 I ec_h0) (ec1702_3440_1_3854 I ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec1702_3440_1_1135 I ec_h0)).1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec1702_3440_1_2977 I ec_h0) (ec1702_3440_1_1519 I ec_h0) (ec1702_3440_1_1628 I ec_h0) ec1702_3440_1_1489 ec1702_3440_1_520 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec1702_3440_1_2977 I ec_h0) ec1702_3440_1_466 (ec1702_3440_1_1227 I ec_h0) ec1702_3440_1_989 ec1702_3440_1_683 (ec1702_3440_1_2985 I ec_h0 ec1702_3440_1_214 ec1702_3440_1_466 (ec1702_3440_1_2539 I ec_h0) (ec1702_3440_1_2974 I ec_h0)) (ec1702_3440_1_2985 I ec_h0 ec1702_3440_1_96 (ec1702_3440_1_1227 I ec_h0) (ec1702_3440_1_1790 I ec_h0) (ec1702_3440_1_3854 I ec_h0))) (ec1702_3440_1_2976 I ec_h0 (nat_lit 1) (ec1702_3440_1_1628 I ec_h0) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec1702_3440_1_4100 I ec_h0)) (ec1702_3440_1_1338 I ec_h0))))) (ec1702_3440_1_4510 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4716 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec1702_3440_1_2618 I A ec_h0 C) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec1702_3440_1_2630 I A ec_h0 C) (ec1702_3440_1_2618 I A ec_h0 C) (ec1702_3440_1_4706 I A ec_h0 ec_h2 C n H h) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec1702_3440_1_2618 I A ec_h0 C) (ec1702_3440_1_2630 I A ec_h0 C) (ec1702_3440_1_4027 I A ec_h0 C))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4759 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) (ec1702_3440_1_1268 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 1) (ec1702_3440_1_331 I A C)) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_300 (ec1702_3440_1_1268 I A C) (ec1702_3440_1_331 I A C) (ec1702_3440_1_4690 I A ec_h0 ec_h2 C n H h) (ec1702_3440_1_538 (ec1702_3440_1_2293 I A C) (Nat.add ec1702_3440_1_1801 ec1702_3440_1_1458) (ec1702_3440_1_1268 I A C) (ec1702_3440_1_535 I A C) ec1702_3440_1_585 ec1702_3440_1_1007 (ec1702_3440_1_2600 I A C (nat_lit 1) (ec1702_3440_1_1268 I A C) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec1702_3440_1_3911 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec1702_3440_1_2594 I A C) (ec1702_3440_1_331 I A C) ec1702_3440_1_824 (nat_lit 2) (ec1702_3440_1_2602 I A C ec1702_3440_1_101 (ec1702_3440_1_331 I A C) (ec1702_3440_1_1427 I A C) (ec1702_3440_1_3649 I A C))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec1702_3440_1_2594 I A C) ec1702_3440_1_1801 ec1702_3440_1_1458 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec1702_3440_1_2594 I A C) (ec1702_3440_1_1268 I A C) (ec1702_3440_1_1144 I A C) ec1702_3440_1_499 ec1702_3440_1_1457 (ec1702_3440_1_2602 I A C (nat_lit 1) (ec1702_3440_1_1268 I A C) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec1702_3440_1_3911 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec1702_3440_1_2594 I A C) (ec1702_3440_1_331 I A C) ec1702_3440_1_466 ec1702_3440_1_827 ec1702_3440_1_1004 (ec1702_3440_1_3912 I A C) (ec1702_3440_1_2600 I A C ec1702_3440_1_201 ec1702_3440_1_466 (ec1702_3440_1_1837 I A C) (ec1702_3440_1_2603 I A C))) (ec1702_3440_1_644 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec1702_3440_1_2594 I A C) ec1702_3440_1_466 (ec1702_3440_1_331 I A C) ec1702_3440_1_980 ec1702_3440_1_827 (ec1702_3440_1_2602 I A C ec1702_3440_1_201 ec1702_3440_1_466 (ec1702_3440_1_1837 I A C) (ec1702_3440_1_2603 I A C)) (ec1702_3440_1_3912 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 48) ec1702_3440_1_370 (ec1702_3440_1_1899 I A C) (Nat.add ec1702_3440_1_1394 ec1702_3440_1_1890) ec1702_3440_1_466 (ec1702_3440_1_331 I A C) (ec1702_3440_1_460 ec1702_3440_1_206) (ec1702_3440_1_484 ec1702_3440_1_78) (ec1702_3440_1_2176 I A C ec1702_3440_1_206 ec1702_3440_1_466 (ec1702_3440_1_1392 I A C) (ec1702_3440_1_2197 I A C)) (ec1702_3440_1_2202 I A C ec1702_3440_1_78 (ec1702_3440_1_331 I A C) ec1702_3440_1_859 (ec1702_3440_1_3467 I A C)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.true (ec1702_3440_1_2218 I A C ec1702_3440_1_1394 ec1702_3440_1_1890 Bool.false Bool.true (ec1702_3440_1_2230 I A C ec1702_3440_1_466 ec1702_3440_1_306 ec1702_3440_1_909 ec1702_3440_1_607 (ec1702_3440_1_2202 I A C ec1702_3440_1_206 ec1702_3440_1_466 (ec1702_3440_1_1392 I A C) (ec1702_3440_1_2197 I A C)) (ec1702_3440_1_3891 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec1702_3440_1_466 ec1702_3440_1_306 ec1702_3440_1_1416)) (ec1702_3440_1_2218 I A C ec1702_3440_1_1365 ec1702_3440_1_1040 Bool.false Bool.true (ec1702_3440_1_2230 I A C ec1702_3440_1_446 (ec1702_3440_1_331 I A C) ec1702_3440_1_760 ec1702_3440_1_843 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec1702_3440_1_2169 I A C) ec1702_3440_1_306 ec1702_3440_1_511 (nat_lit 10) (ec1702_3440_1_2202 I A C (nat_lit 1) ec1702_3440_1_306 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 48)) (ec1702_3440_1_3751 I A C))) (ec1702_3440_1_2176 I A C ec1702_3440_1_78 (ec1702_3440_1_331 I A C) ec1702_3440_1_859 (ec1702_3440_1_3467 I A C)) (ec1702_3440_1_517 n (ec1702_3440_1_331 I A C) (ec1702_3440_1_3160 I A ec_h0 ec_h2 C n H h) (ec1702_3440_1_627 I A ec_h0 ec_h2 C n H h))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec1702_3440_1_2169 I A C) ec1702_3440_1_849 Bool.true (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec1702_3440_1_2169 I A C) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec1702_3440_1_306 (nat_lit 0) ec1702_3440_1_607 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec1702_3440_1_2169 I A C)) (ec1702_3440_1_3891 I A C) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))))))))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4770 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec1702_3440_1_1268 I A C) (ec1702_3440_1_2618 I A ec_h0 C))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec1702_3440_1_1268 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec1702_3440_1_2618 I A ec_h0 C))) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ (ec1702_3440_1_2972 I A ec_h0 C).2.2.2.2.2.2.2.2.2.2.1 ((ec1702_3440_1_2972 I A ec_h0 C).1 (ec1702_3440_1_4690 I A ec_h0 ec_h2 C n H h) (ec1702_3440_1_4716 I A ec_h0 ec_h2 C n H h))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4795 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real (ec1702_3440_1_2332 I A ec_h0 C) (ec1702_3440_1_1950 I A ec_h0 C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4168 I A ec_h0 C) (Nat.add ec1702_3440_1_1387 ec1702_3440_1_1535) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec1702_3440_1_4181 I A ec_h0 C (ec1702_3440_1_2332 I A ec_h0 C) (ec1702_3440_1_1950 I A ec_h0 C) ec1702_3440_1_1387 ec1702_3440_1_1535 (ec1702_3440_1_4178 I A ec_h0 C ec1702_3440_1_241 (ec1702_3440_1_2332 I A ec_h0 C) (ec1702_3440_1_3171 I A ec_h0 C) (ec1702_3440_1_4698 I A ec_h0 C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec1702_3440_1_4168 I A ec_h0 C) (ec1702_3440_1_1880 I A ec_h0 C) ec1702_3440_1_1441 (nat_lit 2) (ec1702_3440_1_4167 I A ec_h0 C ec1702_3440_1_378 (ec1702_3440_1_1880 I A ec_h0 C) (ec1702_3440_1_3599 I A ec_h0 C) (ec1702_3440_1_4686 I A ec_h0 C)))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4820 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4168 I A ec_h0 C) (Nat.add ec1702_3440_1_1387 ec1702_3440_1_1535) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec1702_3440_1_4795 I A ec_h0 C (ec1702_3440_1_1455 I A C (ec1702_3440_1_1345 I ec_h0) (ec1702_3440_1_486 I ec_h0) (ec1702_3440_1_2332 I A ec_h0 C) (ec1702_3440_1_1950 I A ec_h0 C) (ec1702_3440_1_2363 I A ec_h0 C) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.scale (ec1702_3440_1_1412 I A C) (nat_lit 2) (ec1702_3440_1_295 I ec_h0) (ec1702_3440_1_1880 I A ec_h0 C) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec1702_3440_1_1880 I A ec_h0 C))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec1702_3440_1_1345 I ec_h0) (ec1702_3440_1_295 I ec_h0) Bool.false (nat_lit 2) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec1702_3440_1_425 (ec1702_3440_1_295 I ec_h0) Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec1702_3440_1_203))))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4846 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real (ec1702_3440_1_2272 I A ec_h0 C) (ec1702_3440_1_2332 I A ec_h0 C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4168 I A ec_h0 C) (Nat.add ec1702_3440_1_1325 ec1702_3440_1_1385) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec1702_3440_1_4181 I A ec_h0 C (ec1702_3440_1_2272 I A ec_h0 C) (ec1702_3440_1_2332 I A ec_h0 C) ec1702_3440_1_1325 ec1702_3440_1_1385 (ec1702_3440_1_4178 I A ec_h0 C ec1702_3440_1_109 (ec1702_3440_1_2272 I A ec_h0 C) (ec1702_3440_1_2082 I A C) (ec1702_3440_1_4707 I A ec_h0 C)) (ec1702_3440_1_4167 I A ec_h0 C ec1702_3440_1_241 (ec1702_3440_1_2332 I A ec_h0 C) (ec1702_3440_1_3171 I A ec_h0 C) (ec1702_3440_1_4698 I A ec_h0 C))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4855 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4168 I A ec_h0 C) (Nat.mul (Nat.succ (nat_lit 1)) ec1702_3440_1_2305) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec1702_3440_1_4183 I A ec_h0 C ec1702_3440_1_2305 Bool.false (nat_lit 1) (ec1702_3440_1_4820 I A ec_h0 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4857 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4168 I A ec_h0 C) (Nat.add ec1702_3440_1_1325 ec1702_3440_1_1385) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec1702_3440_1_4846 I A ec_h0 C (ec1702_3440_1_1455 I A C (ec1702_3440_1_1227 I ec_h0) (ec1702_3440_1_1345 I ec_h0) (ec1702_3440_1_2272 I A ec_h0 C) (ec1702_3440_1_2332 I A ec_h0 C) (ec1702_3440_1_2285 I A ec_h0 C) (ec1702_3440_1_2363 I A ec_h0 C) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_mul ec1702_3440_1_203 (ec1702_3440_1_23 I ec_h0)))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4893 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4168 I A ec_h0 C) ec1702_3440_1_2621 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4168 I A ec_h0 C) (Nat.add ec1702_3440_1_2375 ec1702_3440_1_2621) (Bool.or Bool.false Bool.true) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec1702_3440_1_4180 I A ec_h0 C ec1702_3440_1_2375 ec1702_3440_1_2621 Bool.false Bool.true (ec1702_3440_1_4855 I A ec_h0 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4937 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13968) ec1702_3440_1_1735 (ec1702_3440_1_4363 I A C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec1702_3440_1_182) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_1735 ec1702_3440_1_796) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4376 I A C n ec1702_3440_1_796 ec1702_3440_1_182 ec1702_3440_1_3106 (ec1702_3440_1_4886 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4980 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13968) ec1702_3440_1_1735 (ec1702_3440_1_4363 I A C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec1702_3440_1_167) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_1735 ec1702_3440_1_501) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4376 I A C n ec1702_3440_1_501 ec1702_3440_1_167 ec1702_3440_1_2939 (ec1702_3440_1_4939 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5015 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29033985212416) ec1702_3440_1_1922 (ec1702_3440_1_4536 I A ec_h0 C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec1702_3440_1_167) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_1922 ec1702_3440_1_1623) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4542 I A ec_h0 C n ec1702_3440_1_1623 ec1702_3440_1_167 (ec1702_3440_1_4315 I A ec_h0 C n) (ec1702_3440_1_4901 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5020 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4379 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec1702_3440_1_167)) (Nat.mul (nat_lit 1) ec1702_3440_1_2060) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4386 I A C n ec1702_3440_1_167 ec1702_3440_1_2060 (nat_lit 1) (ec1702_3440_1_4980 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5023 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13968) ec1702_3440_1_1735 (ec1702_3440_1_4363 I A C n)) ec1702_3440_1_165 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_1735 ec1702_3440_1_354) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4378 I A C n ec1702_3440_1_354 ec1702_3440_1_165 ec1702_3440_1_2702 (ec1702_3440_1_4979 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5025 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13968) ec1702_3440_1_1735 (ec1702_3440_1_4363 I A C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec1702_3440_1_165) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_1735 ec1702_3440_1_354) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4376 I A C n ec1702_3440_1_354 ec1702_3440_1_165 ec1702_3440_1_2702 (ec1702_3440_1_4979 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5062 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4379 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec1702_3440_1_182) ec1702_3440_1_2102 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4379 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec1702_3440_1_308 ec1702_3440_1_182)) (Nat.add ec1702_3440_1_2093 ec1702_3440_1_2102) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4385 I A C n ec1702_3440_1_308 ec1702_3440_1_182 ec1702_3440_1_2093 ec1702_3440_1_2102 (ec1702_3440_1_5020 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5063 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4379 I A C n) ec1702_3440_1_1332 ec1702_3440_1_1878 → @Eq.{1} Real ec1702_3440_1_1332 ec1702_3440_1_165 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4379 I A C n) (Nat.add ec1702_3440_1_1991 ec1702_3440_1_1878) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4384 I A C n ec1702_3440_1_165 ec1702_3440_1_1332 ec1702_3440_1_1991 ec1702_3440_1_1878 (ec1702_3440_1_5025 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5089 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4543 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec1702_3440_1_167)) (Nat.mul (nat_lit 1) ec1702_3440_1_2804) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4548 I A ec_h0 C n ec1702_3440_1_167 ec1702_3440_1_2804 (nat_lit 1) (ec1702_3440_1_5015 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5090 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real (ec1702_3440_1_2630 I A ec_h0 C) (ec1702_3440_1_3065 I A ec_h0 C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4168 I A ec_h0 C) (Nat.add ec1702_3440_1_1609 ec1702_3440_1_2005) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec1702_3440_1_4181 I A ec_h0 C (ec1702_3440_1_2630 I A ec_h0 C) (ec1702_3440_1_3065 I A ec_h0 C) ec1702_3440_1_1609 ec1702_3440_1_2005 (ec1702_3440_1_4178 I A ec_h0 C ec1702_3440_1_743 (ec1702_3440_1_2630 I A ec_h0 C) (ec1702_3440_1_3868 I A ec_h0 C) (ec1702_3440_1_4645 I A ec_h0 C)) (ec1702_3440_1_4912 I A ec_h0 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5096 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13968) ec1702_3440_1_1735 (ec1702_3440_1_4363 I A C n)) ec1702_3440_1_1332 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_1735 ec1702_3440_1_129) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4378 I A C n ec1702_3440_1_129 ec1702_3440_1_1332 ec1702_3440_1_797 (ec1702_3440_1_5059 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5127 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 205424) ec1702_3440_1_1945 (ec1702_3440_1_4580 I A ec_h0 C n)) ec1702_3440_1_1332 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_1945 ec1702_3440_1_1597) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4584 I A ec_h0 C n ec1702_3440_1_1597 ec1702_3440_1_1332 (ec1702_3440_1_4281 I A ec_h0 C n) (ec1702_3440_1_5009 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5133 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_3811 I ec_h0 n) (Nat.add ec1702_3440_1_981 ec1702_3440_1_2308) (Bool.or Bool.true Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_3816 I ec_h0 n ec1702_3440_1_981 ec1702_3440_1_2308 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec1702_3440_1_3811 I ec_h0 n) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec1702_3440_1_1771 n) (nat_lit 0) ec1702_3440_1_816 (ec1702_3440_1_3817 I ec_h0 n) (ec1702_3440_1_3813 I ec_h0 n ec1702_3440_1_96 (ec1702_3440_1_1771 n) (ec1702_3440_1_3242 I ec_h0 n) (ec1702_3440_1_4353 I ec_h0 n)) (ec1702_3440_1_4535 I A ec_h0 ec_h2 C n H h)) (ec1702_3440_1_4966 I ec_h0 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5134 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_2771 I A C) (Nat.add ec1702_3440_1_846 ec1702_3440_1_1086) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec1702_3440_1_2771 I A C) ec1702_3440_1_418 (ec1702_3440_1_745 I A C) ec1702_3440_1_846 ec1702_3440_1_1086 (ec1702_3440_1_2781 I A C ec1702_3440_1_306 ec1702_3440_1_565 (nat_lit 425) (ec1702_3440_1_2758 I A C (nat_lit 1) ec1702_3440_1_306 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44752)) (ec1702_3440_1_3971 I A C))) (ec1702_3440_1_2786 I A C (ec1702_3440_1_502 I A C) ec1702_3440_1_923 (nat_lit 128) (ec1702_3440_1_2759 I A C ec1702_3440_1_246 (ec1702_3440_1_502 I A C) (ec1702_3440_1_2024 I A C) (ec1702_3440_1_2741 I A C))) (ec1702_3440_1_5085 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5145 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_2771 I A C) (Nat.mul (Nat.succ (nat_lit 19)) ec1702_3440_1_1561) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_2785 I A C ec1702_3440_1_1561 Bool.false (nat_lit 19) (ec1702_3440_1_5134 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5148 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_3901 I A C n) (Nat.add ec1702_3440_1_2775 ec1702_3440_1_3271) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_3903 I A C n ec1702_3440_1_2775 ec1702_3440_1_3271 Bool.false Bool.false (ec1702_3440_1_3906 I A C n ec1702_3440_1_2717 Bool.false (nat_lit 2431) (ec1702_3440_1_3910 I A C n (ec1702_3440_1_60 n) (ec1702_3440_1_502 I A C) ec1702_3440_1_1405 ec1702_3440_1_2006 (ec1702_3440_1_3900 I A C n (nat_lit 1) (ec1702_3440_1_60 n) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 117520)) (ec1702_3440_1_4687 I A C n)) (ec1702_3440_1_4402 I A C n) (ec1702_3440_1_4504 I A ec_h0 ec_h2 C n H h))) (ec1702_3440_1_3906 I A C n ec1702_3440_1_3252 Bool.false (nat_lit 127) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec1702_3440_1_3901 I A C n) (ec1702_3440_1_1165 I A C n) (ec1702_3440_1_1010 I A C n) ec1702_3440_1_1954 ec1702_3440_1_2718 (ec1702_3440_1_3900 I A C n ec1702_3440_1_1174 (ec1702_3440_1_1165 I A C n) (ec1702_3440_1_3660 I A C n) (ec1702_3440_1_4401 I A C n)) (ec1702_3440_1_3902 I A C n (ec1702_3440_1_502 I A C) (ec1702_3440_1_60 n) ec1702_3440_1_2006 ec1702_3440_1_1366 (ec1702_3440_1_4402 I A C n) (ec1702_3440_1_4692 I A C n)) (ec1702_3440_1_1143 I A C n (ec1702_3440_1_673 I A C n (ec1702_3440_1_4505 I A ec_h0 ec_h2 C n H h) (ec1702_3440_1_4498 I A ec_h0 ec_h2 C n H h)))))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5153 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_2771 I A C) ec1702_3440_1_1642 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_2771 I A C) (Nat.add ec1702_3440_1_1635 ec1702_3440_1_1642) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec1702_3440_1_2771 I A C) ec1702_3440_1_1635 ec1702_3440_1_1642 Bool.false Bool.false (ec1702_3440_1_5145 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5179 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4168 I A ec_h0 C) (Nat.add ec1702_3440_1_1609 ec1702_3440_1_2005) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec1702_3440_1_5090 I A ec_h0 C (ec1702_3440_1_1455 I A C (ec1702_3440_1_1628 I ec_h0) (ec1702_3440_1_1519 I ec_h0) (ec1702_3440_1_2630 I A ec_h0 C) (ec1702_3440_1_3065 I A ec_h0 C) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec1702_3440_1_1672 I A C (ec1702_3440_1_1628 I ec_h0)) (ec1702_3440_1_2630 I A ec_h0 C) (ec1702_3440_1_2892 I A ec_h0 C) (ec1702_3440_1_1443 I A C (ec1702_3440_1_1628 I ec_h0) (ec1702_3440_1_1856 I A C) (ec1702_3440_1_2067 I ec_h0) (ec1702_3440_1_2892 I A ec_h0 C) (ec1702_3440_1_1468 I A C) (ec1702_3440_1_1671 I ec_h0) (ec1702_3440_1_1683 I A C (ec1702_3440_1_2067 I ec_h0) (ec1702_3440_1_2067 I ec_h0) (ec1702_3440_1_2078 I ec_h0))) (ec1702_3440_1_1675 I ec_h0 (ec1702_3440_1_1412 I A C) (ec1702_3440_1_2067 I ec_h0) (ec1702_3440_1_1856 I A C) (ec1702_3440_1_2892 I A ec_h0 C) (ec1702_3440_1_1671 I ec_h0) (ec1702_3440_1_1468 I A C) (ec1702_3440_1_1466 I A C (ec1702_3440_1_2067 I ec_h0) ec1702_3440_1_306 (ec1702_3440_1_2067 I ec_h0) (ec1702_3440_1_2086 I ec_h0)))) (ec1702_3440_1_1475 I A C ec1702_3440_1_466 (ec1702_3440_1_1227 I ec_h0) (ec1702_3440_1_1953 I A C) (ec1702_3440_1_2272 I A ec_h0 C) (ec1702_3440_1_1965 I A C) (ec1702_3440_1_2285 I A ec_h0 C)) (ec1702_3440_1_1338 I ec_h0))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5180 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4543 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec1702_3440_1_182) ec1702_3440_1_2404 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4543 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec1702_3440_1_308 ec1702_3440_1_182)) (Nat.add ec1702_3440_1_2826 ec1702_3440_1_2404) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec1702_3440_1_4543 I A ec_h0 C n) ec1702_3440_1_308 ec1702_3440_1_182 ec1702_3440_1_2826 ec1702_3440_1_2404 (ec1702_3440_1_5089 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5187 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2066035336255469786904) ec1702_3440_1_1857 (ec1702_3440_1_4629 I A ec_h0 C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec1702_3440_1_1108 I A C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_1857 ec1702_3440_1_1596) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4635 I A ec_h0 C n ec1702_3440_1_1596 (ec1702_3440_1_1108 I A C n) (ec1702_3440_1_4573 I A ec_h0 C n) (ec1702_3440_1_4998 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5196 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_2771 I A C) (Nat.add ec1702_3440_1_1635 ec1702_3440_1_1642) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_5153 I A ec_h0 ec_h2 C n H h (ec1702_3440_1_2785 I A C ec1702_3440_1_1556 Bool.false (nat_lit 127) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec1702_3440_1_2771 I A C) (ec1702_3440_1_853 I A C) (ec1702_3440_1_1495 I A C) ec1702_3440_1_1136 ec1702_3440_1_821 (ec1702_3440_1_2781 I A C (ec1702_3440_1_502 I A C) ec1702_3440_1_1001 (nat_lit 20) (ec1702_3440_1_2758 I A C ec1702_3440_1_246 (ec1702_3440_1_502 I A C) (ec1702_3440_1_2024 I A C) (ec1702_3440_1_2741 I A C))) (ec1702_3440_1_2759 I A C ec1702_3440_1_141 (ec1702_3440_1_1495 I A C) ec1702_3440_1_686 (ec1702_3440_1_3730 I A C)) (ec1702_3440_1_1244 I A C)))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5201 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55902212) ec1702_3440_1_1992 (ec1702_3440_1_4603 I A ec_h0 C n)) ec1702_3440_1_1332 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_1992 ec1702_3440_1_1685) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4611 I A ec_h0 C n ec1702_3440_1_1685 ec1702_3440_1_1332 (ec1702_3440_1_4358 I A ec_h0 C n) (ec1702_3440_1_5067 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5206 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4168 I A ec_h0 C) (Nat.mul (Nat.succ (nat_lit 1)) ec1702_3440_1_2844) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec1702_3440_1_4183 I A ec_h0 C ec1702_3440_1_2844 Bool.false (nat_lit 1) (ec1702_3440_1_5179 I A ec_h0 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5232 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29033985212416) ec1702_3440_1_1922 (ec1702_3440_1_4536 I A ec_h0 C n)) (ec1702_3440_1_3086 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_1922 ec1702_3440_1_1463) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4545 I A ec_h0 C n ec1702_3440_1_1463 (ec1702_3440_1_3086 I A ec_h0 C n) (ec1702_3440_1_4188 I A ec_h0 C n) (ec1702_3440_1_5118 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5238 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec1702_3440_1_3196 I ec_h0 n) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_526 (ec1702_3440_1_3788 I ec_h0 n) ec1702_3440_1_2723 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec1702_3440_1_3196 I ec_h0 n) (nat_lit 0) ec1702_3440_1_546 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec1702_3440_1_3811 I ec_h0 n)) (ec1702_3440_1_3809 I ec_h0 n (nat_lit 1) (ec1702_3440_1_3196 I ec_h0 n) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec1702_3440_1_4444 I ec_h0 n)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec1702_3440_1_5133 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5242 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec1702_3440_1_1429 I A C) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec1702_3440_1_3196 I ec_h0 n) (ec1702_3440_1_1429 I A C)) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec1702_3440_1_3196 I ec_h0 n) (ec1702_3440_1_1429 I A C)).1 (ec1702_3440_1_5238 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5244 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → @LE.le.{0} Real Real.instLE ec1702_3440_1_490 (ec1702_3440_1_1579 I A C) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 44752) ec1702_3440_1_318 (ec1702_3440_1_2530 I A C) (Nat.add ec1702_3440_1_1635 ec1702_3440_1_1642) ec1702_3440_1_490 (ec1702_3440_1_1579 I A C) (Nat.mul (nat_lit 2125) ec1702_3440_1_634) (Nat.mul (nat_lit 32) ec1702_3440_1_719) (ec1702_3440_1_2786 I A C ec1702_3440_1_306 ec1702_3440_1_634 (nat_lit 2125) (ec1702_3440_1_2759 I A C (nat_lit 1) ec1702_3440_1_306 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44752)) (ec1702_3440_1_3971 I A C))) (ec1702_3440_1_2781 I A C (ec1702_3440_1_1495 I A C) ec1702_3440_1_719 (nat_lit 32) (ec1702_3440_1_2758 I A C ec1702_3440_1_141 (ec1702_3440_1_1495 I A C) ec1702_3440_1_686 (ec1702_3440_1_3730 I A C))) (nat_lit 3) (@Eq.refl.{1} Bool Bool.true) Bool.false (ec1702_3440_1_5196 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5249 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 205424) ec1702_3440_1_1945 (ec1702_3440_1_4580 I A ec_h0 C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec1702_3440_1_167) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_1945 ec1702_3440_1_1516) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4582 I A ec_h0 C n ec1702_3440_1_1516 ec1702_3440_1_167 (ec1702_3440_1_4253 I A ec_h0 C n) (ec1702_3440_1_5125 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5273 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4632 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec1702_3440_1_1108 I A C n))) (Nat.mul (nat_lit 8) ec1702_3440_1_2774) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4639 I A ec_h0 C n (ec1702_3440_1_1108 I A C n) ec1702_3440_1_2774 (nat_lit 8) (ec1702_3440_1_5187 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5285 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_2971 I A C) (Nat.add ec1702_3440_1_735 ec1702_3440_1_1065) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec1702_3440_1_2971 I A C) ec1702_3440_1_490 (ec1702_3440_1_1579 I A C) ec1702_3440_1_735 ec1702_3440_1_1065 (ec1702_3440_1_2990 I A C ec1702_3440_1_306 ec1702_3440_1_553 (nat_lit 2125) (ec1702_3440_1_2984 I A C (nat_lit 1) ec1702_3440_1_306 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 565444736)) (ec1702_3440_1_4073 I A C))) (ec1702_3440_1_2989 I A C (ec1702_3440_1_1495 I A C) ec1702_3440_1_945 (nat_lit 32) (ec1702_3440_1_2969 I A C ec1702_3440_1_223 (ec1702_3440_1_1495 I A C) (ec1702_3440_1_1967 I A C) (ec1702_3440_1_2981 I A C))) (ec1702_3440_1_5244 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5292 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_2971 I A C) (Nat.mul (Nat.succ (nat_lit 65535)) ec1702_3440_1_1523) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_3000 I A C ec1702_3440_1_1523 Bool.false (nat_lit 65535) (ec1702_3440_1_5285 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5293 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec1702_3440_1_3196 I ec_h0 n) (ec1702_3440_1_1429 I A C)) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_5242 I A ec_h0 ec_h2 C n H h (ec1702_3440_1_4523 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5296 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_2971 I A C) ec1702_3440_1_2017 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_2971 I A C) (Nat.add ec1702_3440_1_1650 ec1702_3440_1_2017) (Bool.or Bool.false Bool.true) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec1702_3440_1_2971 I A C) ec1702_3440_1_1650 ec1702_3440_1_2017 Bool.false Bool.true (ec1702_3440_1_5292 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5302 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4543 I A ec_h0 C n) ec1702_3440_1_1381 ec1702_3440_1_2399 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4543 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec1702_3440_1_3086 I A ec_h0 C n) ec1702_3440_1_1381) (Nat.add ec1702_3440_1_2705 ec1702_3440_1_2399) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4551 I A ec_h0 C n (ec1702_3440_1_3086 I A ec_h0 C n) ec1702_3440_1_1381 ec1702_3440_1_2705 ec1702_3440_1_2399 (ec1702_3440_1_5232 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5312 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55902212) ec1702_3440_1_1992 (ec1702_3440_1_4603 I A ec_h0 C n)) ec1702_3440_1_167 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_1992 ec1702_3440_1_1613) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4611 I A ec_h0 C n ec1702_3440_1_1613 ec1702_3440_1_167 (ec1702_3440_1_4335 I A ec_h0 C n) (ec1702_3440_1_5199 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5313 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55902212) ec1702_3440_1_1992 (ec1702_3440_1_4603 I A ec_h0 C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec1702_3440_1_167) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_1992 ec1702_3440_1_1613) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4607 I A ec_h0 C n ec1702_3440_1_1613 ec1702_3440_1_167 (ec1702_3440_1_4335 I A ec_h0 C n) (ec1702_3440_1_5199 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5327 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4585 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec1702_3440_1_167)) (Nat.mul (nat_lit 1) ec1702_3440_1_2769) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4594 I A ec_h0 C n ec1702_3440_1_167 ec1702_3440_1_2769 (nat_lit 1) (ec1702_3440_1_5249 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5365 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4632 I A ec_h0 C n) (ec1702_3440_1_1420 I A C) ec1702_3440_1_2182 → @LT.lt.{0} Real Real.instLT (ec1702_3440_1_1176 I A C n) (ec1702_3440_1_1420 I A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4632 I A ec_h0 C n) (Nat.add ec1702_3440_1_2802 ec1702_3440_1_2182) Bool.true :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4638 I A ec_h0 C n (ec1702_3440_1_1176 I A C n) (ec1702_3440_1_1420 I A C) ec1702_3440_1_2802 ec1702_3440_1_2182 (ec1702_3440_1_5273 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5366 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_2971 I A C) (Nat.add ec1702_3440_1_1650 ec1702_3440_1_2017) (Bool.or Bool.false Bool.true) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_5296 I A ec_h0 ec_h2 C n H h (ec1702_3440_1_3000 I A C ec1702_3440_1_1952 Bool.true (nat_lit 31) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec1702_3440_1_2971 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec1702_3440_1_1495 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec1702_3440_1_1420 I A C) ec1702_3440_1_471) ec1702_3440_1_1052 ec1702_3440_1_1369 (ec1702_3440_1_2990 I A C (ec1702_3440_1_1495 I A C) ec1702_3440_1_912 (nat_lit 65536) (ec1702_3440_1_2984 I A C ec1702_3440_1_223 (ec1702_3440_1_1495 I A C) (ec1702_3440_1_1967 I A C) (ec1702_3440_1_2981 I A C))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec1702_3440_1_2971 I A C) (ec1702_3440_1_1420 I A C) ec1702_3440_1_471 ec1702_3440_1_810 ec1702_3440_1_690 (ec1702_3440_1_2969 I A C ec1702_3440_1_52 (ec1702_3440_1_1420 I A C) ec1702_3440_1_726 (ec1702_3440_1_3859 I A C)) (ec1702_3440_1_3170 I A C (nat_lit 1048576) (ec1702_3440_1_4161 I A C))) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.true (ec1702_3440_1_1420 I A C)).2.1 (ec1702_3440_1_1142 I A C))))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5375 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4609 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec1702_3440_1_167)) (Nat.mul (nat_lit 1) ec1702_3440_1_2843) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4617 I A ec_h0 C n ec1702_3440_1_167 ec1702_3440_1_2843 (nat_lit 1) (ec1702_3440_1_5313 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5381 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4585 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec1702_3440_1_182) ec1702_3440_1_2105 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4585 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec1702_3440_1_308 ec1702_3440_1_182)) (Nat.add ec1702_3440_1_2807 ec1702_3440_1_2105) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec1702_3440_1_4585 I A ec_h0 C n) ec1702_3440_1_308 ec1702_3440_1_182 ec1702_3440_1_2807 ec1702_3440_1_2105 (ec1702_3440_1_5327 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5389 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4209 I A ec_h0 C n) (Nat.add (nat_lit 0) ec1702_3440_1_933) Bool.true :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec1702_3440_1_4209 I A ec_h0 C n) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec1702_3440_1_3466 I A ec_h0 C n) (nat_lit 0) ec1702_3440_1_933 (ec1702_3440_1_4211 I A ec_h0 C n) (ec1702_3440_1_4207 I A ec_h0 C n ec1702_3440_1_214 (ec1702_3440_1_3466 I A ec_h0 C n) (ec1702_3440_1_4028 I A ec_h0 C n) (ec1702_3440_1_4208 I A ec_h0 C n)) (ec1702_3440_1_5293 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5400 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → @LT.lt.{0} Real Real.instLT ec1702_3440_1_449 (ec1702_3440_1_1420 I A C) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 565444736) ec1702_3440_1_311 (ec1702_3440_1_2876 I A C) (Nat.add ec1702_3440_1_1650 ec1702_3440_1_2017) ec1702_3440_1_449 (ec1702_3440_1_1420 I A C) (Nat.mul (nat_lit 3303424) ec1702_3440_1_515) (ec1702_3440_1_470 ec1702_3440_1_52) (ec1702_3440_1_3170 I A C (nat_lit 3303424) (ec1702_3440_1_4161 I A C)) (ec1702_3440_1_2984 I A C ec1702_3440_1_52 (ec1702_3440_1_1420 I A C) ec1702_3440_1_726 (ec1702_3440_1_3859 I A C)) (nat_lit 31) (@Eq.refl.{1} Bool Bool.true) (ec1702_3440_1_5366 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5404 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4057 I A ec_h0 C n) (Nat.add ec1702_3440_1_676 ec1702_3440_1_1113) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec1702_3440_1_4057 I A ec_h0 C n) ec1702_3440_1_490 (ec1702_3440_1_1579 I A C) ec1702_3440_1_676 ec1702_3440_1_1113 (ec1702_3440_1_4064 I A ec_h0 C n ec1702_3440_1_306 ec1702_3440_1_629 (nat_lit 2125) (ec1702_3440_1_4053 I A ec_h0 C n (nat_lit 1) ec1702_3440_1_306 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8756)) (ec1702_3440_1_4598 I A ec_h0 C n))) (ec1702_3440_1_4061 I A ec_h0 C n (ec1702_3440_1_1495 I A C) ec1702_3440_1_993 (nat_lit 32) (ec1702_3440_1_4054 I A ec_h0 C n ec1702_3440_1_278 (ec1702_3440_1_1495 I A C) (ec1702_3440_1_4002 I A ec_h0 C n) (ec1702_3440_1_4058 I A ec_h0 C n))) (ec1702_3440_1_5244 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5408 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4209 I A ec_h0 C n) ec1702_3440_1_2165 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4209 I A ec_h0 C n) (Nat.add ec1702_3440_1_1115 ec1702_3440_1_2165) (Bool.or Bool.true Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_4210 I A ec_h0 C n ec1702_3440_1_1115 ec1702_3440_1_2165 Bool.true Bool.false (ec1702_3440_1_5389 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5415 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → @LE.le.{0} Real Real.instLE (ec1702_3440_1_1420 I A C) (ec1702_3440_1_3956 I A ec_h0 C n) → @LT.lt.{0} Real Real.instLT ec1702_3440_1_449 (ec1702_3440_1_3956 I A ec_h0 C n) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW ec1702_3440_1_449 (ec1702_3440_1_1420 I A C) (ec1702_3440_1_3956 I A ec_h0 C n) (ec1702_3440_1_5400 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5421 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4057 I A ec_h0 C n) ec1702_3440_1_1569 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4057 I A ec_h0 C n) (Nat.add ec1702_3440_1_1550 ec1702_3440_1_1569) (Bool.or Bool.false Bool.true) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec1702_3440_1_4057 I A ec_h0 C n) ec1702_3440_1_1550 ec1702_3440_1_1569 Bool.false Bool.true (ec1702_3440_1_5404 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5442 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4609 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec1702_3440_1_182) ec1702_3440_1_2183 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4609 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec1702_3440_1_308 ec1702_3440_1_182)) (Nat.add ec1702_3440_1_2880 ec1702_3440_1_2183) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec1702_3440_1_4609 I A ec_h0 C n) ec1702_3440_1_308 ec1702_3440_1_182 ec1702_3440_1_2880 ec1702_3440_1_2183 (ec1702_3440_1_5375 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5444 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4168 I A ec_h0 C) (Nat.add ec1702_3440_1_2735 ec1702_3440_1_2888) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec1702_3440_1_4180 I A ec_h0 C ec1702_3440_1_2735 ec1702_3440_1_2888 Bool.false Bool.false (ec1702_3440_1_4183 I A ec_h0 C ec1702_3440_1_2671 Bool.false (nat_lit 1) (ec1702_3440_1_4181 I A ec_h0 C (ec1702_3440_1_2618 I A ec_h0 C) (ec1702_3440_1_2630 I A ec_h0 C) ec1702_3440_1_1763 ec1702_3440_1_1592 (ec1702_3440_1_4178 I A ec_h0 C ec1702_3440_1_1077 (ec1702_3440_1_2618 I A ec_h0 C) (ec1702_3440_1_4052 I A ec_h0 C) (ec1702_3440_1_4169 I A ec_h0 C)) (ec1702_3440_1_4167 I A ec_h0 C ec1702_3440_1_743 (ec1702_3440_1_2630 I A ec_h0 C) (ec1702_3440_1_3868 I A ec_h0 C) (ec1702_3440_1_4645 I A ec_h0 C)) (ec1702_3440_1_4027 I A ec_h0 C))) (ec1702_3440_1_5206 I A ec_h0 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5450 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2066035336255469786904) ec1702_3440_1_1857 (ec1702_3440_1_4629 I A ec_h0 C n)) (ec1702_3440_1_1582 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_1857 ec1702_3440_1_1444) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4633 I A ec_h0 C n ec1702_3440_1_1444 (ec1702_3440_1_1582 I A C n) (ec1702_3440_1_4530 I A ec_h0 C n) (ec1702_3440_1_5350 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5460 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_3901 I A C n) (Nat.add ec1702_3440_1_2658 ec1702_3440_1_3684) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_3903 I A C n ec1702_3440_1_2658 ec1702_3440_1_3684 Bool.false Bool.false (ec1702_3440_1_3906 I A C n ec1702_3440_1_2548 Bool.false (nat_lit 2303) (ec1702_3440_1_3910 I A C n ec1702_3440_1_1332 (ec1702_3440_1_60 n) ec1702_3440_1_1825 ec1702_3440_1_1366 (ec1702_3440_1_3900 I A C n ec1702_3440_1_949 ec1702_3440_1_1332 (ec1702_3440_1_3095 n) (ec1702_3440_1_4581 I A C n)) (ec1702_3440_1_4692 I A C n) (ec1702_3440_1_4499 I A ec_h0 ec_h2 C n H h))) (ec1702_3440_1_5148 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5465 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55902212) ec1702_3440_1_1992 (ec1702_3440_1_4603 I A ec_h0 C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec1702_3440_1_2676 I A ec_h0 C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_1992 ec1702_3440_1_1474) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4607 I A ec_h0 C n ec1702_3440_1_1474 (ec1702_3440_1_2676 I A ec_h0 C) (ec1702_3440_1_4202 I A ec_h0 C n) (ec1702_3440_1_5392 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5518 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec1702_3440_1_1412 I A C) ec1702_3440_1_488 → False :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec1702_3440_1_1412 I A C) ec1702_3440_1_488) (ec1702_3440_1_1494 I A C) ec1702_3440_1_1711 (ec1702_3440_1_218 (nat_lit 9) (ec1702_3440_1_1412 I A C) ec1702_3440_1_306 (ec1702_3440_1_4510 I A ec_h0 ec_h2 C n H h)) (ec1702_3440_1_5493 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5519 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4609 I A ec_h0 C n) (ec1702_3440_1_2673 I A ec_h0 C) ec1702_3440_1_2564 → @Eq.{1} Real (ec1702_3440_1_2676 I A ec_h0 C) (ec1702_3440_1_2673 I A ec_h0 C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4609 I A ec_h0 C n) (Nat.add ec1702_3440_1_2765 ec1702_3440_1_2564) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4614 I A ec_h0 C n (ec1702_3440_1_2676 I A ec_h0 C) (ec1702_3440_1_2673 I A ec_h0 C) ec1702_3440_1_2765 ec1702_3440_1_2564 (ec1702_3440_1_5465 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5520 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → @LT.lt.{0} Real Real.instLT ec1702_3440_1_488 (ec1702_3440_1_1412 I A C) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec1702_3440_1_1412 I A C) ec1702_3440_1_488 (ec1702_3440_1_5518 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5541 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29033985212416) ec1702_3440_1_1922 (ec1702_3440_1_4536 I A ec_h0 C n)) ec1702_3440_1_182 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_1922 ec1702_3440_1_1093) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4545 I A ec_h0 C n ec1702_3440_1_1093 ec1702_3440_1_182 (ec1702_3440_1_3929 I ec_h0 n) (ec1702_3440_1_5496 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5542 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29033985212416) ec1702_3440_1_1922 (ec1702_3440_1_4536 I A ec_h0 C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec1702_3440_1_182) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_1922 ec1702_3440_1_1093) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4542 I A ec_h0 C n ec1702_3440_1_1093 ec1702_3440_1_182 (ec1702_3440_1_3929 I ec_h0 n) (ec1702_3440_1_5496 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5544 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4379 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec1702_3440_1_308 ec1702_3440_1_182)) (Nat.add ec1702_3440_1_2093 ec1702_3440_1_2102) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5062 I A C n (ec1702_3440_1_4937 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5546 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_2191 I A C) (Nat.add ec1702_3440_1_606 ec1702_3440_1_603) Bool.true :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_2212 I A C ec1702_3440_1_488 (ec1702_3440_1_1412 I A C) ec1702_3440_1_606 ec1702_3440_1_603 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec1702_3440_1_2191 I A C) ec1702_3440_1_306 ec1702_3440_1_375 (nat_lit 512) (ec1702_3440_1_2167 I A C (nat_lit 1) ec1702_3440_1_306 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2052)) (ec1702_3440_1_3485 I A C))) (ec1702_3440_1_2199 I A C ec1702_3440_1_51 (ec1702_3440_1_1412 I A C) ec1702_3440_1_695 (ec1702_3440_1_2160 I A C)) (ec1702_3440_1_5520 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5549 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_2191 I A C) ec1702_3440_1_877 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_2191 I A C) (Nat.add ec1702_3440_1_1263 ec1702_3440_1_877) (Bool.or Bool.true Bool.true) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec1702_3440_1_2191 I A C) ec1702_3440_1_1263 ec1702_3440_1_877 Bool.true Bool.true (ec1702_3440_1_5546 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5558 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_2191 I A C) (Nat.add ec1702_3440_1_1263 ec1702_3440_1_877) (Bool.or Bool.true Bool.true) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_5549 I A ec_h0 ec_h2 C n H h (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec1702_3440_1_2191 I A C) ec1702_3440_1_532 Bool.true (nat_lit 510) (ec1702_3440_1_2212 I A C OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec1702_3440_1_306 (nat_lit 0) ec1702_3440_1_394 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec1702_3440_1_2191 I A C)) (ec1702_3440_1_3720 I A C) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5563 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4379 I A C n) ec1702_3440_1_165 ec1702_3440_1_1982 → @Eq.{1} Real ec1702_3440_1_165 ec1702_3440_1_839 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4379 I A C n) (Nat.add ec1702_3440_1_3083 ec1702_3440_1_1982) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4384 I A C n ec1702_3440_1_839 ec1702_3440_1_165 ec1702_3440_1_3083 ec1702_3440_1_1982 (ec1702_3440_1_5544 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5568 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → @LE.le.{0} Real Real.instLE ec1702_3440_1_306 (ec1702_3440_1_1412 I A C) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 2052) ec1702_3440_1_277 (ec1702_3440_1_1957 I A C) (Nat.add ec1702_3440_1_1263 ec1702_3440_1_877) ec1702_3440_1_306 (ec1702_3440_1_1412 I A C) ec1702_3440_1_394 (ec1702_3440_1_309 ec1702_3440_1_51) (ec1702_3440_1_3720 I A C) (ec1702_3440_1_2167 I A C ec1702_3440_1_51 (ec1702_3440_1_1412 I A C) ec1702_3440_1_695 (ec1702_3440_1_2160 I A C)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.true (ec1702_3440_1_5558 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5569 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec1702_3440_1_1412 I A C) (ec1702_3440_1_295 I ec_h0))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec1702_3440_1_1412 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec1702_3440_1_295 I ec_h0))) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ (ec1702_3440_1_1497 I A C (ec1702_3440_1_295 I ec_h0)).2 (ec1702_3440_1_5568 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5582 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4543 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec1702_3440_1_182) (Nat.mul (nat_lit 256) ec1702_3440_1_2417) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4550 I A ec_h0 C n ec1702_3440_1_182 ec1702_3440_1_2417 (nat_lit 256) (ec1702_3440_1_5541 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5591 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29033985212416) ec1702_3440_1_1922 (ec1702_3440_1_4536 I A ec_h0 C n) ec1702_3440_1_972 (ec1702_3440_1_3861 I ec_h0 n) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4541 I A ec_h0 C n ec1702_3440_1_972 ec1702_3440_1_1342 (ec1702_3440_1_3861 I ec_h0 n) (ec1702_3440_1_5543 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5593 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29033985212416) ec1702_3440_1_1922 (ec1702_3440_1_4536 I A ec_h0 C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec1702_3440_1_1342) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_1922 ec1702_3440_1_972) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4542 I A ec_h0 C n ec1702_3440_1_972 ec1702_3440_1_1342 (ec1702_3440_1_3861 I ec_h0 n) (ec1702_3440_1_5543 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5626 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @Eq.{1} Real ec1702_3440_1_1332 ec1702_3440_1_165 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4379 I A C n) (Nat.add ec1702_3440_1_1991 ec1702_3440_1_1878) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5063 I A C n (ec1702_3440_1_5096 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5627 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4379 I A C n) (Nat.add ec1702_3440_1_1991 ec1702_3440_1_1878) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5626 I A C n ec1702_3440_1_1508

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5629 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4543 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec1702_3440_1_1342)) (Nat.mul (nat_lit 594) ec1702_3440_1_2357) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4548 I A ec_h0 C n ec1702_3440_1_1342 ec1702_3440_1_2357 (nat_lit 594) (ec1702_3440_1_5593 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5630 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4543 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec1702_3440_1_1342) (Nat.mul (nat_lit 3) ec1702_3440_1_2348) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4571 I A ec_h0 C n (nat_lit 3) (ec1702_3440_1_5592 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5637 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29033985212416) ec1702_3440_1_1922 (ec1702_3440_1_4536 I A ec_h0 C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec1702_3440_1_2226 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_1922 ec1702_3440_1_742) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4542 I A ec_h0 C n ec1702_3440_1_742 (ec1702_3440_1_2226 n) (ec1702_3440_1_3674 I ec_h0 n) (ec1702_3440_1_5591 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5638 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29033985212416) ec1702_3440_1_1922 (ec1702_3440_1_4536 I A ec_h0 C n) ec1702_3440_1_742 (ec1702_3440_1_3674 I ec_h0 n) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4541 I A ec_h0 C n ec1702_3440_1_742 (ec1702_3440_1_2226 n) (ec1702_3440_1_3674 I ec_h0 n) (ec1702_3440_1_5591 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5653 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4379 I A C n) (Nat.mul (Nat.succ (nat_lit 255)) ec1702_3440_1_2944) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4387 I A C n ec1702_3440_1_2944 Bool.false (nat_lit 255) (ec1702_3440_1_5627 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5664 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55902212) ec1702_3440_1_1992 (ec1702_3440_1_4603 I A ec_h0 C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec1702_3440_1_502 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_1992 ec1702_3440_1_1270) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4607 I A ec_h0 C n ec1702_3440_1_1270 (ec1702_3440_1_502 I A C) (ec1702_3440_1_4083 I A ec_h0 C) (ec1702_3440_1_5607 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5671 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4543 I A ec_h0 C n) ec1702_3440_1_291 ec1702_3440_1_2473 → @LE.le.{0} Real Real.instLE ec1702_3440_1_1395 ec1702_3440_1_291 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4543 I A ec_h0 C n) (Nat.add ec1702_3440_1_2411 ec1702_3440_1_2473) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4546 I A ec_h0 C n ec1702_3440_1_1395 ec1702_3440_1_291 ec1702_3440_1_2411 ec1702_3440_1_2473 (ec1702_3440_1_5629 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5673 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4379 I A C n) ec1702_3440_1_3505 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4379 I A C n) (Nat.add ec1702_3440_1_2979 ec1702_3440_1_3505) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4382 I A C n ec1702_3440_1_2979 ec1702_3440_1_3505 Bool.false Bool.false (ec1702_3440_1_5653 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5676 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4543 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec1702_3440_1_2226 n))) (Nat.mul (nat_lit 65536) ec1702_3440_1_2294) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4548 I A ec_h0 C n (ec1702_3440_1_2226 n) ec1702_3440_1_2294 (nat_lit 65536) (ec1702_3440_1_5637 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5679 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29033985212416) ec1702_3440_1_1922 (ec1702_3440_1_4536 I A ec_h0 C n) ec1702_3440_1_577 (ec1702_3440_1_3611 I ec_h0 n) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4541 I A ec_h0 C n ec1702_3440_1_577 ec1702_3440_1_165 (ec1702_3440_1_3611 I ec_h0 n) (ec1702_3440_1_5638 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5681 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29033985212416) ec1702_3440_1_1922 (ec1702_3440_1_4536 I A ec_h0 C n)) ec1702_3440_1_165 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_1922 ec1702_3440_1_577) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4545 I A ec_h0 C n ec1702_3440_1_577 ec1702_3440_1_165 (ec1702_3440_1_3611 I ec_h0 n) (ec1702_3440_1_5638 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5701 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4609 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 20) (ec1702_3440_1_502 I A C))) (Nat.mul (nat_lit 20) ec1702_3440_1_2616) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4617 I A ec_h0 C n (ec1702_3440_1_502 I A C) ec1702_3440_1_2616 (nat_lit 20) (ec1702_3440_1_5664 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5702 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4609 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec1702_3440_1_502 I A C)) (Nat.mul (nat_lit 3) ec1702_3440_1_2614) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4613 I A ec_h0 C n (ec1702_3440_1_502 I A C) ec1702_3440_1_2614 (nat_lit 3) (ec1702_3440_1_5663 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5705 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4609 I A ec_h0 C n) ec1702_3440_1_1401 ec1702_3440_1_2307 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4609 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec1702_3440_1_502 I A C) ec1702_3440_1_1401) (Nat.add ec1702_3440_1_2614 ec1702_3440_1_2307) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4619 I A ec_h0 C n (ec1702_3440_1_502 I A C) ec1702_3440_1_1401 ec1702_3440_1_2614 ec1702_3440_1_2307 (ec1702_3440_1_5663 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5710 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55902212) ec1702_3440_1_1992 (ec1702_3440_1_4603 I A ec_h0 C n)) (ec1702_3440_1_2673 I A ec_h0 C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_1992 ec1702_3440_1_1167) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4611 I A ec_h0 C n ec1702_3440_1_1167 (ec1702_3440_1_2673 I A ec_h0 C) (ec1702_3440_1_3938 I A ec_h0 C) (ec1702_3440_1_5662 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5712 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4487 I A ec_h0 C n) (Nat.add ec1702_3440_1_1819 ec1702_3440_1_1676) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_5612 I A ec_h0 C n (ec1702_3440_1_4696 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5715 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29033985212416) ec1702_3440_1_1922 (ec1702_3440_1_4536 I A ec_h0 C n) ec1702_3440_1_340 (ec1702_3440_1_3072 n) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4541 I A ec_h0 C n ec1702_3440_1_340 (ec1702_3440_1_2644 I ec_h0 n) (ec1702_3440_1_3072 n) (ec1702_3440_1_5679 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5717 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4543 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec1702_3440_1_2137 n) ec1702_3440_1_471) ec1702_3440_1_3071 → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec1702_3440_1_2226 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec1702_3440_1_2137 n) ec1702_3440_1_471) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4543 I A ec_h0 C n) (Nat.add ec1702_3440_1_2341 ec1702_3440_1_3071) Bool.true :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4553 I A ec_h0 C n (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec1702_3440_1_2226 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec1702_3440_1_2137 n) ec1702_3440_1_471) ec1702_3440_1_2341 ec1702_3440_1_3071 (ec1702_3440_1_5676 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5741 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4487 I A ec_h0 C n) (Nat.mul (Nat.succ (nat_lit 3)) ec1702_3440_1_2768) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_4489 I A ec_h0 C n ec1702_3440_1_2768 Bool.false (nat_lit 3) (ec1702_3440_1_5712 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5745 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4609 I A ec_h0 C n) (ec1702_3440_1_1495 I A C) ec1702_3440_1_2493 → @Eq.{1} Real (ec1702_3440_1_1495 I A C) (ec1702_3440_1_853 I A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4609 I A ec_h0 C n) (Nat.add ec1702_3440_1_2691 ec1702_3440_1_2493) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4615 I A ec_h0 C n (ec1702_3440_1_853 I A C) (ec1702_3440_1_1495 I A C) ec1702_3440_1_2691 ec1702_3440_1_2493 (ec1702_3440_1_5701 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5748 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29033985212416) ec1702_3440_1_1922 (ec1702_3440_1_4536 I A ec_h0 C n)) (ec1702_3440_1_2137 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_1922 ec1702_3440_1_275) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4545 I A ec_h0 C n ec1702_3440_1_275 (ec1702_3440_1_2137 n) (ec1702_3440_1_1860 n) (ec1702_3440_1_5715 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5749 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29033985212416) ec1702_3440_1_1922 (ec1702_3440_1_4536 I A ec_h0 C n) ec1702_3440_1_275 (ec1702_3440_1_1860 n) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4541 I A ec_h0 C n ec1702_3440_1_275 (ec1702_3440_1_2137 n) (ec1702_3440_1_1860 n) (ec1702_3440_1_5715 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5753 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55902212) ec1702_3440_1_1992 (ec1702_3440_1_4603 I A ec_h0 C n)) (ec1702_3440_1_1495 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_1992 ec1702_3440_1_1110) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4611 I A ec_h0 C n ec1702_3440_1_1110 (ec1702_3440_1_1495 I A C) (ec1702_3440_1_3862 I A ec_h0 C) (ec1702_3440_1_5709 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5772 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4209 I A ec_h0 C n) (Nat.add ec1702_3440_1_1115 ec1702_3440_1_2165) (Bool.or Bool.true Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_5408 I A ec_h0 ec_h2 C n H h (ec1702_3440_1_5003 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5780 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29033985212416) ec1702_3440_1_1922 (ec1702_3440_1_4536 I A ec_h0 C n) ec1702_3440_1_57 ec1702_3440_1_766 :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4541 I A ec_h0 C n ec1702_3440_1_57 (ec1702_3440_1_1315 n) ec1702_3440_1_766 (ec1702_3440_1_5749 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5786 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4543 I A ec_h0 C n) ec1702_3440_1_471 ec1702_3440_1_2065 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4543 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec1702_3440_1_2137 n) ec1702_3440_1_471) (Nat.add ec1702_3440_1_2100 ec1702_3440_1_2065) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4551 I A ec_h0 C n (ec1702_3440_1_2137 n) ec1702_3440_1_471 ec1702_3440_1_2100 ec1702_3440_1_2065 (ec1702_3440_1_5748 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5791 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4487 I A ec_h0 C n) (Nat.add ec1702_3440_1_2106 ec1702_3440_1_2555) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5773 I A ec_h0 C n (ec1702_3440_1_4507 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5793 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55902212) ec1702_3440_1_1992 (ec1702_3440_1_4603 I A ec_h0 C n)) (ec1702_3440_1_3063 I A ec_h0 C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_1992 ec1702_3440_1_943) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4611 I A ec_h0 C n ec1702_3440_1_943 (ec1702_3440_1_3063 I A ec_h0 C) (ec1702_3440_1_3478 I A C) (ec1702_3440_1_5754 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5808 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29033985212416) ec1702_3440_1_1922 (ec1702_3440_1_4536 I A ec_h0 C n)) ec1702_3440_1_306 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_1922 (nat_lit 1)) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4545 I A ec_h0 C n (nat_lit 1) ec1702_3440_1_306 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 29033985212416)) (ec1702_3440_1_5780 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5814 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4487 I A ec_h0 C n) (Nat.mul (Nat.succ (nat_lit 19)) ec1702_3440_1_3254) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4489 I A ec_h0 C n ec1702_3440_1_3254 Bool.false (nat_lit 19) (ec1702_3440_1_5791 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5822 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4487 I A ec_h0 C n) (Nat.add ec1702_3440_1_1664 ec1702_3440_1_2861) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5810 I A ec_h0 C n (ec1702_3440_1_4422 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5828 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 205424) ec1702_3440_1_1945 (ec1702_3440_1_4580 I A ec_h0 C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec1702_3440_1_182) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_1945 ec1702_3440_1_202) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4582 I A ec_h0 C n ec1702_3440_1_202 ec1702_3440_1_182 ec1702_3440_1_1291 (ec1702_3440_1_5800 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5838 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55902212) ec1702_3440_1_1992 (ec1702_3440_1_4603 I A ec_h0 C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec1702_3440_1_1320 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_1992 ec1702_3440_1_703) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4607 I A ec_h0 C n ec1702_3440_1_703 (ec1702_3440_1_1320 I A C) (ec1702_3440_1_3177 I A C) (ec1702_3440_1_5794 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5839 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4585 I A ec_h0 C n) ec1702_3440_1_167 ec1702_3440_1_2752 → @Eq.{1} Real ec1702_3440_1_167 ec1702_3440_1_1342 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4585 I A ec_h0 C n) (Nat.add ec1702_3440_1_2156 ec1702_3440_1_2752) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4590 I A ec_h0 C n ec1702_3440_1_1342 ec1702_3440_1_167 ec1702_3440_1_2156 ec1702_3440_1_2752 (ec1702_3440_1_5799 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5841 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4543 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec1702_3440_1_306) (Nat.mul (nat_lit 1048576) ec1702_3440_1_1996) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4550 I A ec_h0 C n ec1702_3440_1_306 ec1702_3440_1_1996 (nat_lit 1048576) (ec1702_3440_1_5808 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5843 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec1702_3440_1_3842 I A ec_h0 C n) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_526 (ec1702_3440_1_4201 I A ec_h0 C n) (ec1702_3440_1_1145 ec1702_3440_1_2165) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec1702_3440_1_3842 I A ec_h0 C n) (nat_lit 0) ec1702_3440_1_683 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec1702_3440_1_4209 I A ec_h0 C n)) (ec1702_3440_1_4205 I A ec_h0 C n ec1702_3440_1_96 (ec1702_3440_1_3842 I A ec_h0 C n) (ec1702_3440_1_3193 I A ec_h0 C) (ec1702_3440_1_4538 I A ec_h0 C n)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec1702_3440_1_5772 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5852 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec1702_3440_1_3842 I A ec_h0 C n))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 64) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false ec1702_3440_1_306)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) (ec1702_3440_1_3842 I A ec_h0 C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 64) ec1702_3440_1_306) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_301 (ec1702_3440_1_3842 I A ec_h0 C n) ec1702_3440_1_306 (ec1702_3440_1_5843 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5853 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4487 I A ec_h0 C n) ec1702_3440_1_3273 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4487 I A ec_h0 C n) (Nat.add ec1702_3440_1_3270 ec1702_3440_1_3273) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4491 I A ec_h0 C n ec1702_3440_1_3270 ec1702_3440_1_3273 Bool.false Bool.false (ec1702_3440_1_5814 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5857 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec1702_3440_1_3842 I A ec_h0 C n))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec1702_3440_1_2961 I A ec_h0 C))) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) (ec1702_3440_1_3842 I A ec_h0 C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 1) (ec1702_3440_1_2961 I A ec_h0 C)) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_300 (ec1702_3440_1_3842 I A ec_h0 C n) (ec1702_3440_1_2961 I A ec_h0 C) (ec1702_3440_1_5843 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5859 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4487 I A ec_h0 C n) (Nat.mul (Nat.succ (nat_lit 23)) ec1702_3440_1_3253) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4489 I A ec_h0 C n ec1702_3440_1_3253 Bool.false (nat_lit 23) (ec1702_3440_1_5822 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5860 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → @LT.lt.{0} Real Real.instLT ec1702_3440_1_1715 (ec1702_3440_1_3849 I A ec_h0 C n) → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec1702_3440_1_3842 I A ec_h0 C n) ec1702_3440_1_420 → False :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec1702_3440_1_3842 I A ec_h0 C n) ec1702_3440_1_420) (ec1702_3440_1_3849 I A ec_h0 C n) ec1702_3440_1_1715 (ec1702_3440_1_5852 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5868 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 205424) ec1702_3440_1_1945 (ec1702_3440_1_4580 I A ec_h0 C n)) ec1702_3440_1_165 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_1945 ec1702_3440_1_41) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4584 I A ec_h0 C n ec1702_3440_1_41 ec1702_3440_1_165 ec1702_3440_1_681 (ec1702_3440_1_5830 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5869 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 205424) ec1702_3440_1_1945 (ec1702_3440_1_4580 I A ec_h0 C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec1702_3440_1_165) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_1945 ec1702_3440_1_41) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4582 I A ec_h0 C n ec1702_3440_1_41 ec1702_3440_1_165 ec1702_3440_1_681 (ec1702_3440_1_5830 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5877 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55902212) ec1702_3440_1_1992 (ec1702_3440_1_4603 I A ec_h0 C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec1702_3440_1_1494 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_1992 ec1702_3440_1_593) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4607 I A ec_h0 C n ec1702_3440_1_593 (ec1702_3440_1_1494 I A C) ec1702_3440_1_2615 (ec1702_3440_1_5836 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5881 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4609 I A ec_h0 C n) (ec1702_3440_1_1743 I A C) ec1702_3440_1_3319 → @LE.le.{0} Real Real.instLE (ec1702_3440_1_1320 I A C) (ec1702_3440_1_1743 I A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4609 I A ec_h0 C n) (Nat.add ec1702_3440_1_2358 ec1702_3440_1_3319) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4618 I A ec_h0 C n (ec1702_3440_1_1320 I A C) (ec1702_3440_1_1743 I A C) ec1702_3440_1_2358 ec1702_3440_1_3319 (ec1702_3440_1_5838 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5883 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @Eq.{1} Real ec1702_3440_1_165 ec1702_3440_1_839 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4379 I A C n) (Nat.add ec1702_3440_1_3083 ec1702_3440_1_1982) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5563 I A C n (ec1702_3440_1_5023 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5884 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4379 I A C n) (Nat.add ec1702_3440_1_3083 ec1702_3440_1_1982) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5883 I A C n ec1702_3440_1_892

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5900 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4379 I A C n) (Nat.mul (Nat.succ (nat_lit 255)) ec1702_3440_1_3492) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4387 I A C n ec1702_3440_1_3492 Bool.false (nat_lit 255) (ec1702_3440_1_5884 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5901 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_3901 I A C n) (Nat.add ec1702_3440_1_3631 ec1702_3440_1_3871) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_5251 I A C n (ec1702_3440_1_5460 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5906 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4585 I A ec_h0 C n) ec1702_3440_1_1332 ec1702_3440_1_2803 → @Eq.{1} Real ec1702_3440_1_1332 ec1702_3440_1_165 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4585 I A ec_h0 C n) (Nat.add ec1702_3440_1_2068 ec1702_3440_1_2803) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4590 I A ec_h0 C n ec1702_3440_1_165 ec1702_3440_1_1332 ec1702_3440_1_2068 ec1702_3440_1_2803 (ec1702_3440_1_5869 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5912 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4609 I A ec_h0 C n) (ec1702_3440_1_694 I A C) ec1702_3440_1_2667 → @Eq.{1} Real (ec1702_3440_1_1494 I A C) (ec1702_3440_1_694 I A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4609 I A ec_h0 C n) (Nat.add ec1702_3440_1_2320 ec1702_3440_1_2667) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4614 I A ec_h0 C n (ec1702_3440_1_1494 I A C) (ec1702_3440_1_694 I A C) ec1702_3440_1_2320 ec1702_3440_1_2667 (ec1702_3440_1_5877 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5922 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4543 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec1702_3440_1_308 ec1702_3440_1_182)) (Nat.add ec1702_3440_1_2826 ec1702_3440_1_2404) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5180 I A ec_h0 C n (ec1702_3440_1_5542 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5940 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2066035336255469786904) ec1702_3440_1_1857 (ec1702_3440_1_4629 I A ec_h0 C n)) (ec1702_3440_1_3956 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_1857 ec1702_3440_1_781) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4633 I A ec_h0 C n ec1702_3440_1_781 (ec1702_3440_1_3956 I A ec_h0 C n) (ec1702_3440_1_3434 I A C n) (ec1702_3440_1_5895 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5942 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2066035336255469786904) ec1702_3440_1_1857 (ec1702_3440_1_4629 I A ec_h0 C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec1702_3440_1_3956 I A ec_h0 C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_1857 ec1702_3440_1_781) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4635 I A ec_h0 C n ec1702_3440_1_781 (ec1702_3440_1_3956 I A ec_h0 C n) (ec1702_3440_1_3434 I A C n) (ec1702_3440_1_5895 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5946 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @Eq.{1} Real (ec1702_3440_1_2996 I A ec_h0 C) (ec1702_3440_1_3063 I A ec_h0 C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4609 I A ec_h0 C n) (Nat.add ec1702_3440_1_2962 ec1702_3440_1_2400) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4614 I A ec_h0 C n (ec1702_3440_1_2996 I A ec_h0 C) (ec1702_3440_1_3063 I A ec_h0 C) ec1702_3440_1_2962 ec1702_3440_1_2400 (ec1702_3440_1_4607 I A ec_h0 C n ec1702_3440_1_1955 (ec1702_3440_1_2996 I A ec_h0 C) (ec1702_3440_1_4578 I A ec_h0 C n) (ec1702_3440_1_4605 I A ec_h0 C n)) (ec1702_3440_1_5793 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5948 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55902212) ec1702_3440_1_1992 (ec1702_3440_1_4603 I A ec_h0 C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec1702_3440_1_182) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_1992 ec1702_3440_1_257) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4607 I A ec_h0 C n ec1702_3440_1_257 ec1702_3440_1_182 ec1702_3440_1_1289 (ec1702_3440_1_5909 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5955 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4609 I A ec_h0 C n) ec1702_3440_1_167 ec1702_3440_1_2833 → @Eq.{1} Real ec1702_3440_1_167 ec1702_3440_1_1342 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4609 I A ec_h0 C n) (Nat.add ec1702_3440_1_2265 ec1702_3440_1_2833) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4615 I A ec_h0 C n ec1702_3440_1_1342 ec1702_3440_1_167 ec1702_3440_1_2265 ec1702_3440_1_2833 (ec1702_3440_1_5911 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5961 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4543 I A ec_h0 C n) ec1702_3440_1_165 ec1702_3440_1_2240 → @Eq.{1} Real ec1702_3440_1_165 ec1702_3440_1_839 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4543 I A ec_h0 C n) (Nat.add ec1702_3440_1_3430 ec1702_3440_1_2240) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4552 I A ec_h0 C n ec1702_3440_1_839 ec1702_3440_1_165 ec1702_3440_1_3430 ec1702_3440_1_2240 (ec1702_3440_1_5922 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5977 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4609 I A ec_h0 C n) (Nat.add ec1702_3440_1_2962 ec1702_3440_1_2400) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5946 I A ec_h0 C n (ec1702_3440_1_4531 I A ec_h0 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5983 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55902212) ec1702_3440_1_1992 (ec1702_3440_1_4603 I A ec_h0 C n)) ec1702_3440_1_165 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_1992 ec1702_3440_1_138) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4611 I A ec_h0 C n ec1702_3440_1_138 ec1702_3440_1_165 ec1702_3440_1_851 (ec1702_3440_1_5950 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5984 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55902212) ec1702_3440_1_1992 (ec1702_3440_1_4603 I A ec_h0 C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec1702_3440_1_165) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_1992 ec1702_3440_1_138) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4607 I A ec_h0 C n ec1702_3440_1_138 ec1702_3440_1_165 ec1702_3440_1_851 (ec1702_3440_1_5950 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5988 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2066035336255469786904) ec1702_3440_1_1857 (ec1702_3440_1_4629 I A ec_h0 C n)) (ec1702_3440_1_1420 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_1857 ec1702_3440_1_632) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4633 I A ec_h0 C n ec1702_3440_1_632 (ec1702_3440_1_1420 I A C) (ec1702_3440_1_3094 I A C n) (ec1702_3440_1_5941 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5989 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2066035336255469786904) ec1702_3440_1_1857 (ec1702_3440_1_4629 I A ec_h0 C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec1702_3440_1_1420 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_1857 ec1702_3440_1_632) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4635 I A ec_h0 C n ec1702_3440_1_632 (ec1702_3440_1_1420 I A C) (ec1702_3440_1_3094 I A C n) (ec1702_3440_1_5941 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5997 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4632 I A ec_h0 C n) (ec1702_3440_1_3949 I A ec_h0 C n) ec1702_3440_1_3079 → @Eq.{1} Real (ec1702_3440_1_3956 I A ec_h0 C n) (ec1702_3440_1_3949 I A ec_h0 C n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4632 I A ec_h0 C n) (Nat.add ec1702_3440_1_2268 ec1702_3440_1_3079) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4641 I A ec_h0 C n (ec1702_3440_1_3956 I A ec_h0 C n) (ec1702_3440_1_3949 I A ec_h0 C n) ec1702_3440_1_2268 ec1702_3440_1_3079 (ec1702_3440_1_5942 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6004 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4609 I A ec_h0 C n) (Nat.mul (Nat.succ (nat_lit 65535)) ec1702_3440_1_3508) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4620 I A ec_h0 C n ec1702_3440_1_3508 Bool.false (nat_lit 65535) (ec1702_3440_1_5977 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6012 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55902212) ec1702_3440_1_1992 (ec1702_3440_1_4603 I A ec_h0 C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec1702_3440_1_306) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_1992 (nat_lit 1)) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4607 I A ec_h0 C n (nat_lit 1) ec1702_3440_1_306 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 55902212)) (ec1702_3440_1_5985 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6015 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4609 I A ec_h0 C n) ec1702_3440_1_1332 ec1702_3440_1_2877 → @Eq.{1} Real ec1702_3440_1_1332 ec1702_3440_1_165 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4609 I A ec_h0 C n) (Nat.add ec1702_3440_1_2119 ec1702_3440_1_2877) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4615 I A ec_h0 C n ec1702_3440_1_165 ec1702_3440_1_1332 ec1702_3440_1_2119 ec1702_3440_1_2877 (ec1702_3440_1_5984 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6018 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2066035336255469786904) ec1702_3440_1_1857 (ec1702_3440_1_4629 I A ec_h0 C n)) (ec1702_3440_1_331 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_1857 ec1702_3440_1_337) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4633 I A ec_h0 C n ec1702_3440_1_337 (ec1702_3440_1_331 I A C) (ec1702_3440_1_2915 I A C n) (ec1702_3440_1_5990 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6019 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2066035336255469786904) ec1702_3440_1_1857 (ec1702_3440_1_4629 I A ec_h0 C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec1702_3440_1_331 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_1857 ec1702_3440_1_337) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4635 I A ec_h0 C n ec1702_3440_1_337 (ec1702_3440_1_331 I A C) (ec1702_3440_1_2915 I A C n) (ec1702_3440_1_5990 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6023 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4632 I A ec_h0 C n) (ec1702_3440_1_3956 I A ec_h0 C n) ec1702_3440_1_2249 → @LT.lt.{0} Real Real.instLT (ec1702_3440_1_1420 I A C) (ec1702_3440_1_3956 I A ec_h0 C n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4632 I A ec_h0 C n) (Nat.add ec1702_3440_1_2140 ec1702_3440_1_2249) Bool.true :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4638 I A ec_h0 C n (ec1702_3440_1_1420 I A C) (ec1702_3440_1_3956 I A ec_h0 C n) ec1702_3440_1_2140 ec1702_3440_1_2249 (ec1702_3440_1_5989 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6027 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4543 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec1702_3440_1_3086 I A ec_h0 C n) ec1702_3440_1_1381) (Nat.add ec1702_3440_1_2705 ec1702_3440_1_2399) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5302 I A ec_h0 C n (ec1702_3440_1_5630 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6028 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4609 I A ec_h0 C n) ec1702_3440_1_3469 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4609 I A ec_h0 C n) (Nat.add ec1702_3440_1_3534 ec1702_3440_1_3469) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4616 I A ec_h0 C n ec1702_3440_1_3534 ec1702_3440_1_3469 Bool.false Bool.false (ec1702_3440_1_6004 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6031 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4609 I A ec_h0 C n) ec1702_3440_1_1342 ec1702_3440_1_2269 → @Eq.{1} Real ec1702_3440_1_1342 ec1702_3440_1_306 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4609 I A ec_h0 C n) (Nat.add ec1702_3440_1_2055 ec1702_3440_1_2269) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4615 I A ec_h0 C n ec1702_3440_1_306 ec1702_3440_1_1342 ec1702_3440_1_2055 ec1702_3440_1_2269 (ec1702_3440_1_6012 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6033 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4632 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 11) (ec1702_3440_1_331 I A C))) (Nat.mul (nat_lit 11) ec1702_3440_1_2112) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4639 I A ec_h0 C n (ec1702_3440_1_331 I A C) ec1702_3440_1_2112 (nat_lit 11) (ec1702_3440_1_6019 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6034 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2066035336255469786904) ec1702_3440_1_1857 (ec1702_3440_1_4629 I A ec_h0 C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_1857 ec1702_3440_1_268) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4635 I A ec_h0 C n ec1702_3440_1_268 n (ec1702_3440_1_2784 I A C n) (ec1702_3440_1_6020 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6049 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec1702_3440_1_306 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4609 I A ec_h0 C n) (Nat.add (nat_lit 0) ec1702_3440_1_2066) Bool.true :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4612 I A ec_h0 C n OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec1702_3440_1_306 (nat_lit 0) ec1702_3440_1_2066 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec1702_3440_1_4609 I A ec_h0 C n)) (ec1702_3440_1_6011 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6050 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4609 I A ec_h0 C n) (Nat.add (nat_lit 0) ec1702_3440_1_2066) Bool.true :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_6049 I A ec_h0 C n OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6066 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4632 I A ec_h0 C n) (ec1702_3440_1_331 I A C) ec1702_3440_1_2104 → @LE.le.{0} Real Real.instLE n (ec1702_3440_1_331 I A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4632 I A ec_h0 C n) (Nat.add ec1702_3440_1_2062 ec1702_3440_1_2104) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4636 I A ec_h0 C n n (ec1702_3440_1_331 I A C) ec1702_3440_1_2062 ec1702_3440_1_2104 (ec1702_3440_1_6034 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6068 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4632 I A ec_h0 C n) (ec1702_3440_1_1582 I A C n) ec1702_3440_1_2660 → @LE.le.{0} Real Real.instLE (ec1702_3440_1_560 I A C) (ec1702_3440_1_1582 I A C n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4632 I A ec_h0 C n) (Nat.add ec1702_3440_1_2171 ec1702_3440_1_2660) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4636 I A ec_h0 C n (ec1702_3440_1_560 I A C) (ec1702_3440_1_1582 I A C n) ec1702_3440_1_2171 ec1702_3440_1_2660 (ec1702_3440_1_6033 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6077 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4609 I A ec_h0 C n) (Nat.mul (Nat.succ (nat_lit 2170877)) ec1702_3440_1_2113) Bool.true :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4620 I A ec_h0 C n ec1702_3440_1_2113 Bool.true (nat_lit 2170877) (ec1702_3440_1_6050 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6080 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29033985212416) ec1702_3440_1_1922 (ec1702_3440_1_4536 I A ec_h0 C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec1702_3440_1_3944 I A ec_h0 C n)) (ec1702_3440_1_1963 ec1702_3440_1_1802) → ∀ (n_1 : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 29033985212416) ec1702_3440_1_1922 (Nat.add (Nat.add ec1702_3440_1_4456 ec1702_3440_1_4572) (Nat.mul (Nat.succ n_1) (Nat.add (ec1702_3440_1_1963 ec1702_3440_1_1802) (Nat.add ec1702_3440_1_2705 ec1702_3440_1_2399))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29033985212416) ec1702_3440_1_1922 (ec1702_3440_1_4536 I A ec_h0 C n)) (Nat.add ec1702_3440_1_4456 ec1702_3440_1_4572) Bool.true → @LT.lt.{0} Real Real.instLT (ec1702_3440_1_3342 I A ec_h0 C n) (ec1702_3440_1_3944 I A ec_h0 C n) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 29033985212416) ec1702_3440_1_1922 (ec1702_3440_1_4536 I A ec_h0 C n) (Nat.add ec1702_3440_1_4456 ec1702_3440_1_4572) (ec1702_3440_1_3342 I A ec_h0 C n) (ec1702_3440_1_3944 I A ec_h0 C n) (Nat.add ec1702_3440_1_2705 ec1702_3440_1_2399) (ec1702_3440_1_1963 ec1702_3440_1_1802) (ec1702_3440_1_6027 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6085 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2066035336255469786904) ec1702_3440_1_1857 (ec1702_3440_1_4629 I A ec_h0 C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec1702_3440_1_306) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_1857 (nat_lit 1)) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4635 I A ec_h0 C n (nat_lit 1) ec1702_3440_1_306 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2066035336255469786904)) (ec1702_3440_1_6063 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6096 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4632 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec1702_3440_1_306)) (Nat.mul (nat_lit 18446744073709551616) ec1702_3440_1_1936) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4639 I A ec_h0 C n ec1702_3440_1_306 ec1702_3440_1_1936 (nat_lit 18446744073709551616) (ec1702_3440_1_6085 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6100 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4632 I A ec_h0 C n) (ec1702_3440_1_3940 I A ec_h0 C n) ec1702_3440_1_2286 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4632 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec1702_3440_1_306 (ec1702_3440_1_3940 I A ec_h0 C n)) (Nat.add ec1702_3440_1_1928 ec1702_3440_1_2286) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4642 I A ec_h0 C n ec1702_3440_1_306 (ec1702_3440_1_3940 I A ec_h0 C n) ec1702_3440_1_1928 ec1702_3440_1_2286 (ec1702_3440_1_6084 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6101 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @Eq.{1} Real ec1702_3440_1_167 ec1702_3440_1_1342 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4585 I A ec_h0 C n) (Nat.add ec1702_3440_1_2156 ec1702_3440_1_2752) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5839 I A ec_h0 C n (ec1702_3440_1_5250 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6102 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4585 I A ec_h0 C n) (Nat.add ec1702_3440_1_2156 ec1702_3440_1_2752) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_6101 I A ec_h0 C n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6111 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @Eq.{1} Real ec1702_3440_1_1332 ec1702_3440_1_165 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4585 I A ec_h0 C n) (Nat.add ec1702_3440_1_2068 ec1702_3440_1_2803) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5906 I A ec_h0 C n (ec1702_3440_1_5127 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6112 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4585 I A ec_h0 C n) (Nat.add ec1702_3440_1_2068 ec1702_3440_1_2803) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_6111 I A ec_h0 C n ec1702_3440_1_1508

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6118 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4632 I A ec_h0 C n) (ec1702_3440_1_3842 I A ec_h0 C n) ec1702_3440_1_2340 → @LT.lt.{0} Real Real.instLT ec1702_3440_1_420 (ec1702_3440_1_3842 I A ec_h0 C n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4632 I A ec_h0 C n) (Nat.add ec1702_3440_1_1997 ec1702_3440_1_2340) Bool.true :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4638 I A ec_h0 C n ec1702_3440_1_420 (ec1702_3440_1_3842 I A ec_h0 C n) ec1702_3440_1_1997 ec1702_3440_1_2340 (ec1702_3440_1_6096 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6119 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4585 I A ec_h0 C n) (Nat.mul (Nat.succ (nat_lit 3839)) ec1702_3440_1_3331) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4593 I A ec_h0 C n ec1702_3440_1_3331 Bool.false (nat_lit 3839) (ec1702_3440_1_6102 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6122 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @Eq.{1} Real (ec1702_3440_1_2676 I A ec_h0 C) (ec1702_3440_1_2673 I A ec_h0 C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4609 I A ec_h0 C n) (Nat.add ec1702_3440_1_2765 ec1702_3440_1_2564) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5519 I A ec_h0 C n (ec1702_3440_1_5710 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6129 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @LE.le.{0} Real Real.instLE ec1702_3440_1_1395 ec1702_3440_1_291 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4543 I A ec_h0 C n) (Nat.add ec1702_3440_1_2411 ec1702_3440_1_2473) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5671 I A ec_h0 C n (ec1702_3440_1_5582 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6130 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4543 I A ec_h0 C n) (Nat.add ec1702_3440_1_2411 ec1702_3440_1_2473) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_6129 I A ec_h0 C n ec1702_3440_1_899

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6131 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4609 I A ec_h0 C n) (Nat.add ec1702_3440_1_2765 ec1702_3440_1_2564) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_6122 I A ec_h0 C n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.true (ec1702_3440_1_2618 I A ec_h0 C) (ec1702_3440_1_2630 I A ec_h0 C) (ec1702_3440_1_4027 I A ec_h0 C))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6133 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4585 I A ec_h0 C n) (Nat.mul (Nat.succ (nat_lit 3839)) ec1702_3440_1_3315) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4593 I A ec_h0 C n ec1702_3440_1_3315 Bool.false (nat_lit 3839) (ec1702_3440_1_6112 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6135 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4585 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec1702_3440_1_308 ec1702_3440_1_182)) (Nat.add ec1702_3440_1_2807 ec1702_3440_1_2105) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5381 I A ec_h0 C n (ec1702_3440_1_5828 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6136 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (n_1 : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 29033985212416) ec1702_3440_1_1922 (Nat.add (Nat.add ec1702_3440_1_4456 ec1702_3440_1_4572) (Nat.mul (Nat.succ n_1) (Nat.add (ec1702_3440_1_1963 ec1702_3440_1_1802) (Nat.add ec1702_3440_1_2705 ec1702_3440_1_2399))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29033985212416) ec1702_3440_1_1922 (ec1702_3440_1_4536 I A ec_h0 C n)) (Nat.add ec1702_3440_1_4456 ec1702_3440_1_4572) Bool.true → @LT.lt.{0} Real Real.instLT (ec1702_3440_1_3342 I A ec_h0 C n) (ec1702_3440_1_3944 I A ec_h0 C n) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_6080 I A ec_h0 C n (ec1702_3440_1_4542 I A ec_h0 C n ec1702_3440_1_1802 (ec1702_3440_1_3944 I A ec_h0 C n) (ec1702_3440_1_4452 I A ec_h0 C n) (ec1702_3440_1_4700 I A ec_h0 C n))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6137 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 29033985212416) ec1702_3440_1_1922 (Nat.add (Nat.add ec1702_3440_1_4456 ec1702_3440_1_4572) (Nat.mul (Nat.succ (nat_lit 34359738367)) (Nat.add (ec1702_3440_1_1963 ec1702_3440_1_1802) (Nat.add ec1702_3440_1_2705 ec1702_3440_1_2399))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29033985212416) ec1702_3440_1_1922 (ec1702_3440_1_4536 I A ec_h0 C n)) (Nat.add ec1702_3440_1_4456 ec1702_3440_1_4572) Bool.true → @LT.lt.{0} Real Real.instLT (ec1702_3440_1_3342 I A ec_h0 C n) (ec1702_3440_1_3944 I A ec_h0 C n) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_6136 I A ec_h0 C n (nat_lit 34359738367)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6138 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29033985212416) ec1702_3440_1_1922 (ec1702_3440_1_4536 I A ec_h0 C n)) (Nat.add ec1702_3440_1_4456 ec1702_3440_1_4572) Bool.true → @LT.lt.{0} Real Real.instLT (ec1702_3440_1_3342 I A ec_h0 C n) (ec1702_3440_1_3944 I A ec_h0 C n) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_6137 I A ec_h0 C n (@Eq.refl.{1} Bool Bool.true)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6139 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4585 I A ec_h0 C n) ec1702_3440_1_3939 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4585 I A ec_h0 C n) (Nat.add ec1702_3440_1_3357 ec1702_3440_1_3939) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4587 I A ec_h0 C n ec1702_3440_1_3357 ec1702_3440_1_3939 Bool.false Bool.false (ec1702_3440_1_6119 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6143 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4543 I A ec_h0 C n) (Nat.mul (Nat.succ (nat_lit 2147483647)) ec1702_3440_1_3322) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4549 I A ec_h0 C n ec1702_3440_1_3322 Bool.false (nat_lit 2147483647) (ec1702_3440_1_6130 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6148 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4609 I A ec_h0 C n) (Nat.mul (Nat.succ (nat_lit 65535)) ec1702_3440_1_3431) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4620 I A ec_h0 C n ec1702_3440_1_3431 Bool.false (nat_lit 65535) (ec1702_3440_1_6131 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6149 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4585 I A ec_h0 C n) ec1702_3440_1_3625 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4585 I A ec_h0 C n) (Nat.add ec1702_3440_1_3340 ec1702_3440_1_3625) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4587 I A ec_h0 C n ec1702_3440_1_3340 ec1702_3440_1_3625 Bool.false Bool.false (ec1702_3440_1_6133 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6151 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4585 I A ec_h0 C n) ec1702_3440_1_165 ec1702_3440_1_2044 → @Eq.{1} Real ec1702_3440_1_165 ec1702_3440_1_839 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4585 I A ec_h0 C n) (Nat.add ec1702_3440_1_3330 ec1702_3440_1_2044) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4590 I A ec_h0 C n ec1702_3440_1_839 ec1702_3440_1_165 ec1702_3440_1_3330 ec1702_3440_1_2044 (ec1702_3440_1_6135 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6161 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @Eq.{1} Real ec1702_3440_1_167 ec1702_3440_1_1342 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4609 I A ec_h0 C n) (Nat.add ec1702_3440_1_2265 ec1702_3440_1_2833) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5955 I A ec_h0 C n (ec1702_3440_1_5312 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6162 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4609 I A ec_h0 C n) (Nat.add ec1702_3440_1_2265 ec1702_3440_1_2833) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_6161 I A ec_h0 C n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6172 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @Eq.{1} Real ec1702_3440_1_1332 ec1702_3440_1_165 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4609 I A ec_h0 C n) (Nat.add ec1702_3440_1_2119 ec1702_3440_1_2877) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_6015 I A ec_h0 C n (ec1702_3440_1_5201 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6173 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4609 I A ec_h0 C n) (Nat.add ec1702_3440_1_2119 ec1702_3440_1_2877) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_6172 I A ec_h0 C n ec1702_3440_1_1508

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6179 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4609 I A ec_h0 C n) (Nat.mul (Nat.succ (nat_lit 1048575)) ec1702_3440_1_3377) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4620 I A ec_h0 C n ec1702_3440_1_3377 Bool.false (nat_lit 1048575) (ec1702_3440_1_6162 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6185 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4609 I A ec_h0 C n) (Nat.mul (Nat.succ (nat_lit 1048575)) ec1702_3440_1_3360) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4620 I A ec_h0 C n ec1702_3440_1_3360 Bool.false (nat_lit 1048575) (ec1702_3440_1_6173 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6188 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @LT.lt.{0} Real Real.instLT (ec1702_3440_1_1176 I A C n) (ec1702_3440_1_1420 I A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4632 I A ec_h0 C n) (Nat.add ec1702_3440_1_2802 ec1702_3440_1_2182) Bool.true :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5365 I A ec_h0 C n (ec1702_3440_1_5988 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6192 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4609 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec1702_3440_1_308 ec1702_3440_1_182)) (Nat.add ec1702_3440_1_2880 ec1702_3440_1_2183) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5442 I A ec_h0 C n (ec1702_3440_1_5948 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6196 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4609 I A ec_h0 C n) ec1702_3440_1_3958 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4609 I A ec_h0 C n) (Nat.add ec1702_3440_1_3404 ec1702_3440_1_3958) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4616 I A ec_h0 C n ec1702_3440_1_3404 ec1702_3440_1_3958 Bool.false Bool.false (ec1702_3440_1_6179 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6199 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4609 I A ec_h0 C n) ec1702_3440_1_3652 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4609 I A ec_h0 C n) (Nat.add ec1702_3440_1_3385 ec1702_3440_1_3652) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4616 I A ec_h0 C n ec1702_3440_1_3385 ec1702_3440_1_3652 Bool.false Bool.false (ec1702_3440_1_6185 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6201 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @Eq.{1} Real (ec1702_3440_1_1495 I A C) (ec1702_3440_1_853 I A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4609 I A ec_h0 C n) (Nat.add ec1702_3440_1_2691 ec1702_3440_1_2493) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5745 I A ec_h0 C n (ec1702_3440_1_5753 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6204 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4609 I A ec_h0 C n) (Nat.add ec1702_3440_1_2691 ec1702_3440_1_2493) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_6201 I A ec_h0 C n (ec1702_3440_1_1244 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6205 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4609 I A ec_h0 C n) ec1702_3440_1_165 ec1702_3440_1_2128 → @Eq.{1} Real ec1702_3440_1_165 ec1702_3440_1_839 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4609 I A ec_h0 C n) (Nat.add ec1702_3440_1_3373 ec1702_3440_1_2128) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4615 I A ec_h0 C n ec1702_3440_1_839 ec1702_3440_1_165 ec1702_3440_1_3373 ec1702_3440_1_2128 (ec1702_3440_1_6192 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6212 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_3901 I A C n) (Nat.add ec1702_3440_1_4003 ec1702_3440_1_4123) (Bool.or Bool.true Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_5618 I A C n (ec1702_3440_1_5901 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6213 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4609 I A ec_h0 C n) (Nat.mul (Nat.succ (nat_lit 65535)) ec1702_3440_1_3374) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4620 I A ec_h0 C n ec1702_3440_1_3374 Bool.false (nat_lit 65535) (ec1702_3440_1_6204 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6221 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4379 I A C n) (Nat.add ec1702_3440_1_2979 ec1702_3440_1_3505) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5673 I A C n (ec1702_3440_1_5900 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6222 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4609 I A ec_h0 C n) ec1702_3440_1_3354 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4609 I A ec_h0 C n) (Nat.add ec1702_3440_1_3405 ec1702_3440_1_3354) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4616 I A ec_h0 C n ec1702_3440_1_3405 ec1702_3440_1_3354 Bool.false Bool.false (ec1702_3440_1_6213 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6224 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4379 I A C n) ec1702_3440_1_3679 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4379 I A C n) (Nat.add ec1702_3440_1_3815 ec1702_3440_1_3679) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4382 I A C n ec1702_3440_1_3815 ec1702_3440_1_3679 Bool.false Bool.false (ec1702_3440_1_6221 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6226 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @Eq.{1} Real (ec1702_3440_1_1494 I A C) (ec1702_3440_1_694 I A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4609 I A ec_h0 C n) (Nat.add ec1702_3440_1_2320 ec1702_3440_1_2667) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5912 I A ec_h0 C n (ec1702_3440_1_5702 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6227 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4609 I A ec_h0 C n) (Nat.add ec1702_3440_1_2320 ec1702_3440_1_2667) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_6226 I A ec_h0 C n (ec1702_3440_1_1245 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6228 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4543 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec1702_3440_1_2137 n) ec1702_3440_1_471) (Nat.add ec1702_3440_1_2100 ec1702_3440_1_2065) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5786 I A ec_h0 C n (ec1702_3440_1_5841 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6230 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @LE.le.{0} Real Real.instLE (ec1702_3440_1_560 I A C) (ec1702_3440_1_1582 I A C n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4632 I A ec_h0 C n) (Nat.add ec1702_3440_1_2171 ec1702_3440_1_2660) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_6068 I A ec_h0 C n (ec1702_3440_1_5450 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6231 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @Eq.{1} Real ec1702_3440_1_165 ec1702_3440_1_839 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4543 I A ec_h0 C n) (Nat.add ec1702_3440_1_3430 ec1702_3440_1_2240) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5961 I A ec_h0 C n (ec1702_3440_1_5681 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6232 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4543 I A ec_h0 C n) (Nat.add ec1702_3440_1_3430 ec1702_3440_1_2240) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_6231 I A ec_h0 C n ec1702_3440_1_892

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6235 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4609 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec1702_3440_1_502 I A C) ec1702_3440_1_1401) (Nat.add ec1702_3440_1_2614 ec1702_3440_1_2307) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5705 I A ec_h0 C n (ec1702_3440_1_5953 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6236 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4609 I A ec_h0 C n) (Nat.mul (Nat.succ (nat_lit 65535)) ec1702_3440_1_3333) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4620 I A ec_h0 C n ec1702_3440_1_3333 Bool.false (nat_lit 65535) (ec1702_3440_1_6227 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6244 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4543 I A ec_h0 C n) (Nat.mul (Nat.succ (nat_lit 549755813887)) ec1702_3440_1_3682) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4549 I A ec_h0 C n ec1702_3440_1_3682 Bool.false (nat_lit 549755813887) (ec1702_3440_1_6232 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6246 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → @LT.lt.{0} Real Real.instLT (ec1702_3440_1_2003 I A C n) (ec1702_3440_1_1495 I A C) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 117520) ec1702_3440_1_1314 (ec1702_3440_1_3867 I A C n) (Nat.add ec1702_3440_1_4003 ec1702_3440_1_4123) (ec1702_3440_1_2003 I A C n) (ec1702_3440_1_1495 I A C) (Nat.add ec1702_3440_1_1923 ec1702_3440_1_1750) (ec1702_3440_1_1357 ec1702_3440_1_1130) (ec1702_3440_1_3902 I A C n (ec1702_3440_1_1165 I A C n) ec1702_3440_1_1381 ec1702_3440_1_1923 ec1702_3440_1_1750 (ec1702_3440_1_3899 I A C n ec1702_3440_1_1174 (ec1702_3440_1_1165 I A C n) (ec1702_3440_1_3660 I A C n) (ec1702_3440_1_4401 I A C n)) (ec1702_3440_1_3907 I A C n ec1702_3440_1_1342 ec1702_3440_1_1692 (nat_lit 3) (ec1702_3440_1_4667 I A C n))) (ec1702_3440_1_3900 I A C n ec1702_3440_1_1130 (ec1702_3440_1_1495 I A C) (ec1702_3440_1_3448 n) (ec1702_3440_1_4516 I A C n)) (nat_lit 127) (@Eq.refl.{1} Bool Bool.true) (ec1702_3440_1_6212 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6251 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4487 I A ec_h0 C n) (Nat.add ec1702_3440_1_3270 ec1702_3440_1_3273) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5853 I A ec_h0 C n (ec1702_3440_1_5859 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6256 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4543 I A ec_h0 C n) ec1702_3440_1_3341 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4543 I A ec_h0 C n) (Nat.add ec1702_3440_1_3688 ec1702_3440_1_3341) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4554 I A ec_h0 C n ec1702_3440_1_3688 ec1702_3440_1_3341 Bool.false Bool.false (ec1702_3440_1_6244 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6257 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → ec1702_3440_1_1440 I A C (ec1702_3440_1_1176 I A C n) → False :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (ec1702_3440_1_1440 I A C (ec1702_3440_1_1176 I A C n)) (ec1702_3440_1_1495 I A C) (ec1702_3440_1_2003 I A C n) (ec1702_3440_1_1652 I A C (ec1702_3440_1_1108 I A C n) (ec1702_3440_1_4511 I A ec_h0 ec_h2 C n H h)) (ec1702_3440_1_6246 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6258 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → @LT.lt.{0} Real Real.instLT (ec1702_3440_1_1176 I A C n) (ec1702_3440_1_1420 I A C) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_1454 I A C (ec1702_3440_1_1176 I A C n) (ec1702_3440_1_6257 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6260 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4632 I A ec_h0 C n) (Nat.add ec1702_3440_1_2171 ec1702_3440_1_2660) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_6230 I A ec_h0 C n (ec1702_3440_1_4696 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6276 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4632 I A ec_h0 C n) (Nat.mul (Nat.succ (nat_lit 7)) ec1702_3440_1_3293) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_4640 I A ec_h0 C n ec1702_3440_1_3293 Bool.false (nat_lit 7) (ec1702_3440_1_6260 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6307 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @Eq.{1} Real ec1702_3440_1_1342 ec1702_3440_1_306 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4609 I A ec_h0 C n) (Nat.add ec1702_3440_1_2055 ec1702_3440_1_2269) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_6031 I A ec_h0 C n (ec1702_3440_1_5910 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6308 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4609 I A ec_h0 C n) (Nat.add ec1702_3440_1_2055 ec1702_3440_1_2269) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_6307 I A ec_h0 C n ec1702_3440_1_1706

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6313 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @LT.lt.{0} Real Real.instLT (ec1702_3440_1_1420 I A C) (ec1702_3440_1_3956 I A ec_h0 C n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4632 I A ec_h0 C n) (Nat.add ec1702_3440_1_2140 ec1702_3440_1_2249) Bool.true :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_6023 I A ec_h0 C n (ec1702_3440_1_5940 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6321 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4609 I A ec_h0 C n) (Nat.mul (Nat.succ (nat_lit 3219455)) ec1702_3440_1_3117) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4620 I A ec_h0 C n ec1702_3440_1_3117 Bool.false (nat_lit 3219455) (ec1702_3440_1_6308 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6326 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4609 I A ec_h0 C n) ec1702_3440_1_3874 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4609 I A ec_h0 C n) (Nat.add ec1702_3440_1_3148 ec1702_3440_1_3874) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4616 I A ec_h0 C n ec1702_3440_1_3148 ec1702_3440_1_3874 Bool.false Bool.false (ec1702_3440_1_6321 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6329 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4585 I A ec_h0 C n) (Nat.add ec1702_3440_1_2409 ec1702_3440_1_3350) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_6293 I A ec_h0 C n (ec1702_3440_1_4770 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6330 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @LT.lt.{0} Real Real.instLT ec1702_3440_1_420 (ec1702_3440_1_3842 I A ec_h0 C n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4632 I A ec_h0 C n) (Nat.add ec1702_3440_1_1997 ec1702_3440_1_2340) Bool.true :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_6118 I A ec_h0 C n (ec1702_3440_1_5844 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6332 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4632 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec1702_3440_1_306 (ec1702_3440_1_3940 I A ec_h0 C n)) (Nat.add ec1702_3440_1_1928 ec1702_3440_1_2286) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_6100 I A ec_h0 C n (ec1702_3440_1_5894 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6333 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4585 I A ec_h0 C n) (Nat.mul (Nat.succ (nat_lit 255)) ec1702_3440_1_3665) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_4593 I A ec_h0 C n ec1702_3440_1_3665 Bool.false (nat_lit 255) (ec1702_3440_1_6329 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6338 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @LE.le.{0} Real Real.instLE n (ec1702_3440_1_331 I A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4632 I A ec_h0 C n) (Nat.add ec1702_3440_1_2062 ec1702_3440_1_2104) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_6066 I A ec_h0 C n (ec1702_3440_1_6018 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6339 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4632 I A ec_h0 C n) (Nat.add ec1702_3440_1_2062 ec1702_3440_1_2104) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_6338 I A ec_h0 C n (ec1702_3440_1_627 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6340 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4585 I A ec_h0 C n) ec1702_3440_1_3752 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4585 I A ec_h0 C n) (Nat.add ec1702_3440_1_3676 ec1702_3440_1_3752) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_4587 I A ec_h0 C n ec1702_3440_1_3676 ec1702_3440_1_3752 Bool.false Bool.false (ec1702_3440_1_6333 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6344 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4487 I A ec_h0 C n) (Nat.add ec1702_3440_1_1980 ec1702_3440_1_1796) Bool.true :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_5425 I A ec_h0 C n (ec1702_3440_1_6258 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6345 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @Eq.{1} Real ec1702_3440_1_165 ec1702_3440_1_839 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4585 I A ec_h0 C n) (Nat.add ec1702_3440_1_3330 ec1702_3440_1_2044) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_6151 I A ec_h0 C n (ec1702_3440_1_5868 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6346 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4585 I A ec_h0 C n) (Nat.add ec1702_3440_1_3330 ec1702_3440_1_2044) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_6345 I A ec_h0 C n ec1702_3440_1_892

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6347 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4632 I A ec_h0 C n) (Nat.mul (Nat.succ (nat_lit 39)) ec1702_3440_1_3064) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_4640 I A ec_h0 C n ec1702_3440_1_3064 Bool.false (nat_lit 39) (ec1702_3440_1_6339 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6350 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4487 I A ec_h0 C n) (Nat.mul (Nat.succ (nat_lit 2)) ec1702_3440_1_2929) Bool.true :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_4489 I A ec_h0 C n ec1702_3440_1_2929 Bool.true (nat_lit 2) (ec1702_3440_1_6344 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6355 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4609 I A ec_h0 C n) (Nat.add ec1702_3440_1_2549 ec1702_3440_1_3380) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_6334 I A ec_h0 C n ((ec1702_3440_1_2449 I A ec_h0 C).2.2.2.2.2.2.2.2.2.2.1 (ec1702_3440_1_4706 I A ec_h0 ec_h2 C n H h))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6356 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4585 I A ec_h0 C n) (Nat.mul (Nat.succ (nat_lit 3839)) ec1702_3440_1_3607) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4593 I A ec_h0 C n ec1702_3440_1_3607 Bool.false (nat_lit 3839) (ec1702_3440_1_6346 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6359 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4632 I A ec_h0 C n) ec1702_3440_1_3551 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4632 I A ec_h0 C n) (Nat.add ec1702_3440_1_3101 ec1702_3440_1_3551) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_4637 I A ec_h0 C n ec1702_3440_1_3101 ec1702_3440_1_3551 Bool.false Bool.false (ec1702_3440_1_6347 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6360 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4487 I A ec_h0 C n) ec1702_3440_1_2815 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4487 I A ec_h0 C n) (Nat.add ec1702_3440_1_2955 ec1702_3440_1_2815) (Bool.or Bool.true Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_4491 I A ec_h0 C n ec1702_3440_1_2955 ec1702_3440_1_2815 Bool.true Bool.false (ec1702_3440_1_6350 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6364 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4609 I A ec_h0 C n) (Nat.mul (Nat.succ (nat_lit 65535)) ec1702_3440_1_3695) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_4620 I A ec_h0 C n ec1702_3440_1_3695 Bool.false (nat_lit 65535) (ec1702_3440_1_6355 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6371 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4609 I A ec_h0 C n) ec1702_3440_1_3691 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4609 I A ec_h0 C n) (Nat.add ec1702_3440_1_3707 ec1702_3440_1_3691) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_4616 I A ec_h0 C n ec1702_3440_1_3707 ec1702_3440_1_3691 Bool.false Bool.false (ec1702_3440_1_6364 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6373 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec1702_3440_1_2226 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec1702_3440_1_2137 n) ec1702_3440_1_471) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4543 I A ec_h0 C n) (Nat.add ec1702_3440_1_2341 ec1702_3440_1_3071) Bool.true :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5717 I A ec_h0 C n (ec1702_3440_1_6228 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6374 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4585 I A ec_h0 C n) (Nat.add ec1702_3440_1_2367 ec1702_3440_1_3282) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_6337 I A ec_h0 C n (ec1702_3440_1_4759 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6378 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4585 I A ec_h0 C n) (Nat.mul (Nat.succ (nat_lit 255)) ec1702_3440_1_3626) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_4593 I A ec_h0 C n ec1702_3440_1_3626 Bool.false (nat_lit 255) (ec1702_3440_1_6374 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6379 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4609 I A ec_h0 C n) (Nat.add ec1702_3440_1_3534 ec1702_3440_1_3469) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_6028 I A ec_h0 C n (ec1702_3440_1_6148 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6382 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4585 I A ec_h0 C n) ec1702_3440_1_3653 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4585 I A ec_h0 C n) (Nat.add ec1702_3440_1_3639 ec1702_3440_1_3653) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_4587 I A ec_h0 C n ec1702_3440_1_3639 ec1702_3440_1_3653 Bool.false Bool.false (ec1702_3440_1_6378 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6385 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4543 I A ec_h0 C n) (Nat.add ec1702_3440_1_2341 ec1702_3440_1_3071) Bool.true :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_6373 I A ec_h0 C n ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.true (ec1702_3440_1_2137 n)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec1702_3440_1_2137 n) (ec1702_3440_1_3301 n (ec1702_3440_1_890 ec1702_3440_1_2290) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec1702_3440_1_2137 n) (nat_lit 0) ec1702_3440_1_683 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec1702_3440_1_3300 n)) (ec1702_3440_1_4244 n) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec1702_3440_1_3314 n ec1702_3440_1_847 ec1702_3440_1_2290 Bool.true Bool.false (ec1702_3440_1_3325 n ec1702_3440_1_306 (nat_lit 0) ec1702_3440_1_520 (ec1702_3440_1_3320 n) (ec1702_3440_1_4333 n) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule) (ec1702_3440_1_3628 n Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec1702_3440_1_3300 n) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec1702_3440_1_1771 n) (nat_lit 0) ec1702_3440_1_933 (ec1702_3440_1_3320 n) (ec1702_3440_1_4017 n) (ec1702_3440_1_3860 n)) (ec1702_3440_1_4625 n))))))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6386 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4609 I A ec_h0 C n) (Nat.add ec1702_3440_1_2398 ec1702_3440_1_3382) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_6353 I A ec_h0 C n (ec1702_3440_1_4770 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6388 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4609 I A ec_h0 C n) ec1702_3440_1_4135 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4609 I A ec_h0 C n) (Nat.add ec1702_3440_1_3927 ec1702_3440_1_4135) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4616 I A ec_h0 C n ec1702_3440_1_3927 ec1702_3440_1_4135 Bool.false Bool.false (ec1702_3440_1_6379 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6392 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4543 I A ec_h0 C n) (Nat.mul (Nat.succ (nat_lit 524287)) ec1702_3440_1_3544) Bool.true :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4549 I A ec_h0 C n ec1702_3440_1_3544 Bool.true (nat_lit 524287) (ec1702_3440_1_6385 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6393 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4609 I A ec_h0 C n) (Nat.mul (Nat.succ (nat_lit 65535)) ec1702_3440_1_3686) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_4620 I A ec_h0 C n ec1702_3440_1_3686 Bool.false (nat_lit 65535) (ec1702_3440_1_6386 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6395 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @Eq.{1} Real ec1702_3440_1_165 ec1702_3440_1_839 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4609 I A ec_h0 C n) (Nat.add ec1702_3440_1_3373 ec1702_3440_1_2128) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_6205 I A ec_h0 C n (ec1702_3440_1_5983 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6396 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4609 I A ec_h0 C n) (Nat.add ec1702_3440_1_3373 ec1702_3440_1_2128) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_6395 I A ec_h0 C n ec1702_3440_1_892

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6399 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4543 I A ec_h0 C n) ec1702_3440_1_3785 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4543 I A ec_h0 C n) (Nat.add ec1702_3440_1_3560 ec1702_3440_1_3785) (Bool.or Bool.true Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4554 I A ec_h0 C n ec1702_3440_1_3560 ec1702_3440_1_3785 Bool.true Bool.false (ec1702_3440_1_6392 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6401 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4609 I A ec_h0 C n) (Nat.mul (Nat.succ (nat_lit 1048575)) ec1702_3440_1_3642) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4620 I A ec_h0 C n ec1702_3440_1_3642 Bool.false (nat_lit 1048575) (ec1702_3440_1_6396 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6402 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @LE.le.{0} Real Real.instLE (ec1702_3440_1_1320 I A C) (ec1702_3440_1_1743 I A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4609 I A ec_h0 C n) (Nat.add ec1702_3440_1_2358 ec1702_3440_1_3319) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5881 I A ec_h0 C n (ec1702_3440_1_6235 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6405 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4585 I A ec_h0 C n) (Nat.add ec1702_3440_1_2729 ec1702_3440_1_3206) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_6315 I A ec_h0 C n (ec1702_3440_1_5569 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6407 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4585 I A ec_h0 C n) (Nat.mul (Nat.succ (nat_lit 255)) ec1702_3440_1_3643) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_4593 I A ec_h0 C n ec1702_3440_1_3643 Bool.false (nat_lit 255) (ec1702_3440_1_6405 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6413 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4609 I A ec_h0 C n) (Nat.add ec1702_3440_1_2358 ec1702_3440_1_3319) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_6402 I A ec_h0 C n (ec1702_3440_1_4759 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6417 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4609 I A ec_h0 C n) (Nat.mul (Nat.succ (nat_lit 65535)) ec1702_3440_1_3641) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_4620 I A ec_h0 C n ec1702_3440_1_3641 Bool.false (nat_lit 65535) (ec1702_3440_1_6413 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6419 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4609 I A ec_h0 C n) ec1702_3440_1_2217 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4609 I A ec_h0 C n) (Nat.add ec1702_3440_1_3651 ec1702_3440_1_2217) (Bool.or Bool.false Bool.true) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_4616 I A ec_h0 C n ec1702_3440_1_3651 ec1702_3440_1_2217 Bool.false Bool.true (ec1702_3440_1_6417 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6421 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4487 I A ec_h0 C n) (Nat.add ec1702_3440_1_3030 ec1702_3440_1_3807) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_6076 I A ec_h0 C n (ec1702_3440_1_6251 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6425 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4487 I A ec_h0 C n) ec1702_3440_1_3827 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4487 I A ec_h0 C n) (Nat.add ec1702_3440_1_3980 ec1702_3440_1_3827) (Bool.or Bool.false Bool.true) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4491 I A ec_h0 C n ec1702_3440_1_3980 ec1702_3440_1_3827 Bool.false Bool.true (ec1702_3440_1_6421 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6431 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4487 I A ec_h0 C n) (Nat.add ec1702_3440_1_2955 ec1702_3440_1_2815) (Bool.or Bool.true Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_6360 I A ec_h0 ec_h2 C n H h (ec1702_3440_1_5741 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6433 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4543 I A ec_h0 C n) (Nat.add ec1702_3440_1_3688 ec1702_3440_1_3341) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_6256 I A ec_h0 C n (ec1702_3440_1_6143 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6434 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4543 I A ec_h0 C n) ec1702_3440_1_4131 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4543 I A ec_h0 C n) (Nat.add ec1702_3440_1_3969 ec1702_3440_1_4131) (Bool.or Bool.false Bool.true) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4554 I A ec_h0 C n ec1702_3440_1_3969 ec1702_3440_1_4131 Bool.false Bool.true (ec1702_3440_1_6433 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6437 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @Eq.{1} Real (ec1702_3440_1_3956 I A ec_h0 C n) (ec1702_3440_1_3949 I A ec_h0 C n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4632 I A ec_h0 C n) (Nat.add ec1702_3440_1_2268 ec1702_3440_1_3079) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5997 I A ec_h0 C n (ec1702_3440_1_6332 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6439 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4632 I A ec_h0 C n) (Nat.add ec1702_3440_1_2268 ec1702_3440_1_3079) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_6437 I A ec_h0 C n (ec1702_3440_1_3947 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6442 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4632 I A ec_h0 C n) (Nat.add ec1702_3440_1_2802 ec1702_3440_1_2182) Bool.true :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_6188 I A ec_h0 C n (ec1702_3440_1_6258 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6444 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4632 I A ec_h0 C n) (Nat.mul (Nat.succ (nat_lit 22)) ec1702_3440_1_3538) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4640 I A ec_h0 C n ec1702_3440_1_3538 Bool.false (nat_lit 22) (ec1702_3440_1_6439 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6449 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4632 I A ec_h0 C n) (Nat.mul (Nat.succ (nat_lit 5)) ec1702_3440_1_3351) Bool.true :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_4640 I A ec_h0 C n ec1702_3440_1_3351 Bool.true (nat_lit 5) (ec1702_3440_1_6442 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6452 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4609 I A ec_h0 C n) (Nat.add ec1702_3440_1_3405 ec1702_3440_1_3354) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_6222 I A ec_h0 C n (ec1702_3440_1_6236 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6453 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4632 I A ec_h0 C n) ec1702_3440_1_3326 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4632 I A ec_h0 C n) (Nat.add ec1702_3440_1_3368 ec1702_3440_1_3326) (Bool.or Bool.true Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_4637 I A ec_h0 C n ec1702_3440_1_3368 ec1702_3440_1_3326 Bool.true Bool.false (ec1702_3440_1_6449 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6459 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4585 I A ec_h0 C n) (Nat.add ec1702_3440_1_3340 ec1702_3440_1_3625) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_6149 I A ec_h0 C n (ec1702_3440_1_6356 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6468 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4609 I A ec_h0 C n) (Nat.add ec1702_3440_1_3651 ec1702_3440_1_2217) (Bool.or Bool.false Bool.true) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_6419 I A ec_h0 ec_h2 C n H h (ec1702_3440_1_6077 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6471 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4609 I A ec_h0 C n) ec1702_3440_1_4040 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4609 I A ec_h0 C n) (Nat.add ec1702_3440_1_3818 ec1702_3440_1_4040) (Bool.or Bool.true Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_4616 I A ec_h0 C n ec1702_3440_1_3818 ec1702_3440_1_4040 Bool.true Bool.false (ec1702_3440_1_6468 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6472 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4609 I A ec_h0 C n) (Nat.add ec1702_3440_1_3385 ec1702_3440_1_3652) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_6199 I A ec_h0 C n (ec1702_3440_1_6401 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6479 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4609 I A ec_h0 C n) (Nat.add ec1702_3440_1_3707 ec1702_3440_1_3691) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_6371 I A ec_h0 ec_h2 C n H h (ec1702_3440_1_6393 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6480 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4609 I A ec_h0 C n) ec1702_3440_1_4340 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4609 I A ec_h0 C n) (Nat.add ec1702_3440_1_4094 ec1702_3440_1_4340) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_4616 I A ec_h0 C n ec1702_3440_1_4094 ec1702_3440_1_4340 Bool.false Bool.false (ec1702_3440_1_6479 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6481 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4585 I A ec_h0 C n) (Nat.add ec1702_3440_1_3357 ec1702_3440_1_3939) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_6139 I A ec_h0 C n (ec1702_3440_1_6459 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6483 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4632 I A ec_h0 C n) (Nat.add ec1702_3440_1_3368 ec1702_3440_1_3326) (Bool.or Bool.true Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_6453 I A ec_h0 ec_h2 C n H h (ec1702_3440_1_6276 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6485 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4585 I A ec_h0 C n) (Nat.add ec1702_3440_1_3639 ec1702_3440_1_3653) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_6382 I A ec_h0 ec_h2 C n H h (ec1702_3440_1_6407 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6486 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4632 I A ec_h0 C n) ec1702_3440_1_4014 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4632 I A ec_h0 C n) (Nat.add ec1702_3440_1_3856 ec1702_3440_1_4014) (Bool.or Bool.true Bool.true) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_4637 I A ec_h0 C n ec1702_3440_1_3856 ec1702_3440_1_4014 Bool.true Bool.true (ec1702_3440_1_6483 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6488 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4585 I A ec_h0 C n) ec1702_3440_1_4258 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4585 I A ec_h0 C n) (Nat.add ec1702_3440_1_4030 ec1702_3440_1_4258) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_4587 I A ec_h0 C n ec1702_3440_1_4030 ec1702_3440_1_4258 Bool.false Bool.false (ec1702_3440_1_6485 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6493 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4609 I A ec_h0 C n) (Nat.add ec1702_3440_1_3148 ec1702_3440_1_3874) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_6326 I A ec_h0 C n (ec1702_3440_1_6452 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6496 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4609 I A ec_h0 C n) (Nat.add ec1702_3440_1_3404 ec1702_3440_1_3958) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_6196 I A ec_h0 C n (ec1702_3440_1_6472 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6520 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4585 I A ec_h0 C n) (Nat.add ec1702_3440_1_3890 ec1702_3440_1_4118) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_6375 I A ec_h0 C n (ec1702_3440_1_6481 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6521 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4609 I A ec_h0 C n) (Nat.add ec1702_3440_1_3927 ec1702_3440_1_4135) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_6388 I A ec_h0 C n (ec1702_3440_1_6496 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6528 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4609 I A ec_h0 C n) (Nat.add ec1702_3440_1_3818 ec1702_3440_1_4040) (Bool.or Bool.true Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_6471 I A ec_h0 ec_h2 C n H h (ec1702_3440_1_6493 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6529 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4609 I A ec_h0 C n) ec1702_3440_1_4369 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4609 I A ec_h0 C n) (Nat.add ec1702_3440_1_4287 ec1702_3440_1_4369) (Bool.or Bool.true Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_4616 I A ec_h0 C n ec1702_3440_1_4287 ec1702_3440_1_4369 Bool.true Bool.false (ec1702_3440_1_6528 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6548 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4585 I A ec_h0 C n) (Nat.add ec1702_3440_1_4088 ec1702_3440_1_4355) (Bool.or Bool.true Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_6508 I A ec_h0 C n (ec1702_3440_1_6520 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6549 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4585 I A ec_h0 C n) ec1702_3440_1_4579 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4585 I A ec_h0 C n) (Nat.add ec1702_3440_1_4450 ec1702_3440_1_4579) (Bool.or Bool.true Bool.true) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4587 I A ec_h0 C n ec1702_3440_1_4450 ec1702_3440_1_4579 Bool.true Bool.true (ec1702_3440_1_6548 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6551 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4609 I A ec_h0 C n) (Nat.add ec1702_3440_1_4287 ec1702_3440_1_4369) (Bool.or Bool.true Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_6529 I A ec_h0 ec_h2 C n H h (ec1702_3440_1_6521 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6552 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4609 I A ec_h0 C n) ec1702_3440_1_4596 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4609 I A ec_h0 C n) (Nat.add ec1702_3440_1_4519 ec1702_3440_1_4596) (Bool.or Bool.true Bool.true) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_4616 I A ec_h0 C n ec1702_3440_1_4519 ec1702_3440_1_4596 Bool.true Bool.true (ec1702_3440_1_6551 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6556 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (k : Nat) (s : Bool) (n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4466 I A C n) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4466 I A C n) (Nat.mul (Nat.succ n_1) k) s :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4472 I A C n

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6559 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4556 I A C n) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4556 I A C n) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4556 I A C n) (Nat.add k l) (Bool.or s t) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4567 I A C n

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6561 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4466 I A C n) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4466 I A C n) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4466 I A C n) (Nat.add k l) (Bool.or s t) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4471 I A C n

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6588 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 72) ec1702_3440_1_1168 (ec1702_3440_1_4146 I A ec_h0 C) ec1702_3440_1_743 (ec1702_3440_1_3868 I A ec_h0 C) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec1702_3440_1_4670 I A ec_h0 C

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6593 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 72) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 72) ec1702_3440_1_1168 (ec1702_3440_1_4146 I A ec_h0 C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 72) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 72) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 72) ec1702_3440_1_1168 (ec1702_3440_1_4146 I A ec_h0 C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_1168 d) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec1702_3440_1_4178 I A ec_h0 C

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6595 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4168 I A ec_h0 C) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4168 I A ec_h0 C) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4168 I A ec_h0 C) (Nat.add k l) (Bool.or s t) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec1702_3440_1_4180 I A ec_h0 C

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6596 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 72) ec1702_3440_1_1168 (ec1702_3440_1_4146 I A ec_h0 C)) (ec1702_3440_1_2618 I A ec_h0 C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_1168 ec1702_3440_1_1077) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec1702_3440_1_4527 I A ec_h0 C

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6602 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (k : Nat) (s : Bool) (n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4609 I A ec_h0 C n) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4609 I A ec_h0 C n) (Nat.mul (Nat.succ n_1) k) s :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4620 I A ec_h0 C n

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6645 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4609 I A ec_h0 C n) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4609 I A ec_h0 C n) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4609 I A ec_h0 C n) (Nat.add k l) (Bool.or s t) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4616 I A ec_h0 C n

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6647 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (k : Nat) (s : Bool) (n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4585 I A ec_h0 C n) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4585 I A ec_h0 C n) (Nat.mul (Nat.succ n_1) k) s :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4593 I A ec_h0 C n

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6653 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4585 I A ec_h0 C n) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4585 I A ec_h0 C n) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4585 I A ec_h0 C n) (Nat.add k l) (Bool.or s t) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4587 I A ec_h0 C n

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6672 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → Not (ec1702_3440_1_18 (ec1702_3440_1_3956 I A ec_h0 C n) (ec1702_3440_1_1420 I A C)) → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec1702_3440_1_1420 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec1702_3440_1_6622 I A ec_h0 C n)) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) (h_1 : Not (ec1702_3440_1_18 (ec1702_3440_1_3956 I A ec_h0 C n) (ec1702_3440_1_1420 I A C))) ↦ ec1702_3440_1_1492 I A C (ec1702_3440_1_6622 I A ec_h0 C n) (ec1702_3440_1_6671 I A ec_h0 C n h_1) (ec1702_3440_1_4511 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6673 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → Not (ec1702_3440_1_18 (ec1702_3440_1_3956 I A ec_h0 C n) (ec1702_3440_1_1420 I A C)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_3976 I A ec_h0 C n) (Nat.add ec1702_3440_1_612 ec1702_3440_1_558) Bool.true :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) (h_1 : Not (ec1702_3440_1_18 (ec1702_3440_1_3956 I A ec_h0 C n) (ec1702_3440_1_1420 I A C))) ↦ ec1702_3440_1_3979 I A ec_h0 C n ec1702_3440_1_456 (ec1702_3440_1_6624 I A ec_h0 C n) ec1702_3440_1_612 ec1702_3440_1_558 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec1702_3440_1_6626 I A ec_h0 C n) ec1702_3440_1_306 ec1702_3440_1_411 (nat_lit 3303423) (ec1702_3440_1_3978 I A ec_h0 C n (nat_lit 1) ec1702_3440_1_306 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 13213696)) (ec1702_3440_1_4429 I A ec_h0 C n))) (ec1702_3440_1_3977 I A ec_h0 C n ec1702_3440_1_84 (ec1702_3440_1_6624 I A ec_h0 C n) ec1702_3440_1_862 (ec1702_3440_1_3975 I A ec_h0 C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 13213704) ec1702_3440_1_348 (ec1702_3440_1_4312 I A ec_h0 C n) (Nat.add ec1702_3440_1_1374 ec1702_3440_1_1831) ec1702_3440_1_456 (ec1702_3440_1_6624 I A ec_h0 C n) (Nat.mul (nat_lit 3303423) ec1702_3440_1_568) (ec1702_3440_1_423 ec1702_3440_1_228) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec1702_3440_1_6636 I A ec_h0 C n) ec1702_3440_1_306 ec1702_3440_1_568 (nat_lit 3303423) (ec1702_3440_1_4682 I A ec_h0 C n)) (ec1702_3440_1_6615 I A ec_h0 C n ec1702_3440_1_228 (ec1702_3440_1_6624 I A ec_h0 C n) (ec1702_3440_1_3996 I A ec_h0 C n) (ec1702_3440_1_4326 I A ec_h0 C n)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec1702_3440_1_6636 I A ec_h0 C n) ec1702_3440_1_1374 ec1702_3440_1_1831 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec1702_3440_1_6636 I A ec_h0 C n) ec1702_3440_1_449 (ec1702_3440_1_6622 I A ec_h0 C n) ec1702_3440_1_764 ec1702_3440_1_801 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec1702_3440_1_6636 I A ec_h0 C n) ec1702_3440_1_306 ec1702_3440_1_616 (nat_lit 3303424) (ec1702_3440_1_6615 I A ec_h0 C n (nat_lit 1) ec1702_3440_1_306 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 13213704)) (ec1702_3440_1_4666 I A ec_h0 C n))) (ec1702_3440_1_4324 I A ec_h0 C n ec1702_3440_1_53 (ec1702_3440_1_6622 I A ec_h0 C n) ec1702_3440_1_680 (ec1702_3440_1_4610 I A ec_h0 C n)) (ec1702_3440_1_5415 I A ec_h0 ec_h2 C n H h (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken (ec1702_3440_1_6584 I A C) (ec1702_3440_1_6622 I A ec_h0 C n) (ec1702_3440_1_6671 I A ec_h0 C n h_1)))) (ec1702_3440_1_4803 I A ec_h0 C n)))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6674 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → Not (ec1702_3440_1_18 (ec1702_3440_1_3956 I A ec_h0 C n) (ec1702_3440_1_1420 I A C)) → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec1702_3440_1_6624 I A ec_h0 C n) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) (h_1 : Not (ec1702_3440_1_18 (ec1702_3440_1_3956 I A ec_h0 C n) (ec1702_3440_1_1420 I A C))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 13213696) ec1702_3440_1_274 (ec1702_3440_1_6599 I A ec_h0 C n) (ec1702_3440_1_1297 ec1702_3440_1_893) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec1702_3440_1_6624 I A ec_h0 C n) (nat_lit 0) ec1702_3440_1_594 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec1702_3440_1_6626 I A ec_h0 C n)) (ec1702_3440_1_6635 I A ec_h0 C n) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec1702_3440_1_6621 I A ec_h0 C n ec1702_3440_1_893 Bool.true Bool.true (ec1702_3440_1_6673 I A ec_h0 ec_h2 C n H h h_1) (ec1702_3440_1_6649 I A ec_h0 C n (nat_lit 3303422) (ec1702_3440_1_6628 I A ec_h0 C n)))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6675 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → Not (ec1702_3440_1_18 (ec1702_3440_1_3956 I A ec_h0 C n) (ec1702_3440_1_1420 I A C)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) (ec1702_3440_1_6622 I A ec_h0 C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 1) (ec1702_3440_1_6624 I A ec_h0 C n)) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) (h_1 : Not (ec1702_3440_1_18 (ec1702_3440_1_3956 I A ec_h0 C n) (ec1702_3440_1_1420 I A C))) ↦ ec1702_3440_1_300 (ec1702_3440_1_6622 I A ec_h0 C n) (ec1702_3440_1_6624 I A ec_h0 C n) (ec1702_3440_1_1500 I A C (ec1702_3440_1_6622 I A ec_h0 C n) (ec1702_3440_1_1142 I A C) (ec1702_3440_1_6671 I A ec_h0 C n h_1)) (ec1702_3440_1_538 (ec1702_3440_1_4311 I A ec_h0 C n) (Nat.add ec1702_3440_1_1827 ec1702_3440_1_1384) (ec1702_3440_1_6622 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec1702_3440_1_6624 I A ec_h0 C n)) ec1702_3440_1_827 (Nat.mul (nat_lit 2) ec1702_3440_1_980) (ec1702_3440_1_4321 I A ec_h0 C n ec1702_3440_1_101 (ec1702_3440_1_6622 I A ec_h0 C n) ec1702_3440_1_765 (ec1702_3440_1_4608 I A ec_h0 C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec1702_3440_1_6609 I A ec_h0 C n) (ec1702_3440_1_6624 I A ec_h0 C n) ec1702_3440_1_980 (nat_lit 2) (ec1702_3440_1_6637 I A ec_h0 C n ec1702_3440_1_201 (ec1702_3440_1_6624 I A ec_h0 C n) (ec1702_3440_1_3995 I A ec_h0 C n) (ec1702_3440_1_4323 I A ec_h0 C n))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (ec1702_3440_1_4849 I A ec_h0 C n (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec1702_3440_1_6609 I A ec_h0 C n) ec1702_3440_1_306 (ec1702_3440_1_6624 I A ec_h0 C n) ec1702_3440_1_499 ec1702_3440_1_1004 (ec1702_3440_1_6637 I A ec_h0 C n (nat_lit 1) ec1702_3440_1_306 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec1702_3440_1_4665 I A ec_h0 C n)) (ec1702_3440_1_4606 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 13213696) ec1702_3440_1_274 (ec1702_3440_1_6599 I A ec_h0 C n) (ec1702_3440_1_1297 ec1702_3440_1_888) ec1702_3440_1_306 (ec1702_3440_1_6624 I A ec_h0 C n) ec1702_3440_1_404 ec1702_3440_1_594 (ec1702_3440_1_4513 I A ec_h0 C n) (ec1702_3440_1_6635 I A ec_h0 C n) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.true (ec1702_3440_1_6621 I A ec_h0 C n ec1702_3440_1_888 Bool.true Bool.true (ec1702_3440_1_6673 I A ec_h0 ec_h2 C n H h h_1) (ec1702_3440_1_6649 I A ec_h0 C n (nat_lit 3303421) (ec1702_3440_1_6628 I A ec_h0 C n)))))))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6676 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → Not (ec1702_3440_1_18 (ec1702_3440_1_3956 I A ec_h0 C n) (ec1702_3440_1_1420 I A C)) → @LT.lt.{0} Real Real.instLT ec1702_3440_1_475 (ec1702_3440_1_6650 I A ec_h0 C n) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) (h_1 : Not (ec1702_3440_1_18 (ec1702_3440_1_3956 I A ec_h0 C n) (ec1702_3440_1_1420 I A C))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 8884) ec1702_3440_1_500 (ec1702_3440_1_4338 I A ec_h0 C n) (Nat.add ec1702_3440_1_1576 ec1702_3440_1_3006) ec1702_3440_1_475 (ec1702_3440_1_6650 I A ec_h0 C n) (Nat.mul (nat_lit 2093) ec1702_3440_1_842) (Nat.mul (nat_lit 32) ec1702_3440_1_1178) (ec1702_3440_1_6651 I A ec_h0 C n ec1702_3440_1_306 ec1702_3440_1_842 (nat_lit 2093) (ec1702_3440_1_6601 I A ec_h0 C n)) (ec1702_3440_1_6660 I A ec_h0 C n (ec1702_3440_1_6607 I A ec_h0 C n) ec1702_3440_1_1178 (nat_lit 32) (ec1702_3440_1_6669 I A ec_h0 C n ec1702_3440_1_310 (ec1702_3440_1_6607 I A ec_h0 C n) (ec1702_3440_1_4031 I A ec_h0 C n) (ec1702_3440_1_4344 I A ec_h0 C n))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec1702_3440_1_6667 I A ec_h0 C n ec1702_3440_1_1576 ec1702_3440_1_3006 Bool.false Bool.true (ec1702_3440_1_6665 I A ec_h0 C n ec1702_3440_1_1467 Bool.false (nat_lit 31) (ec1702_3440_1_4348 I A ec_h0 C n ec1702_3440_1_1342 ec1702_3440_1_306 ec1702_3440_1_917 ec1702_3440_1_842 (ec1702_3440_1_6669 I A ec_h0 C n ec1702_3440_1_157 ec1702_3440_1_1342 ec1702_3440_1_807 (ec1702_3440_1_4671 I A ec_h0 C n)) (ec1702_3440_1_6601 I A ec_h0 C n) ec1702_3440_1_2585)) (ec1702_3440_1_6667 I A ec_h0 C n ec1702_3440_1_1700 ec1702_3440_1_2334 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec1702_3440_1_4346 I A ec_h0 C n) ec1702_3440_1_490 (ec1702_3440_1_6658 I A ec_h0 C n) ec1702_3440_1_959 ec1702_3440_1_1169 (ec1702_3440_1_6660 I A ec_h0 C n ec1702_3440_1_306 ec1702_3440_1_701 (nat_lit 2125) (ec1702_3440_1_6669 I A ec_h0 C n (nat_lit 1) ec1702_3440_1_306 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8884)) (ec1702_3440_1_4684 I A ec_h0 C n))) (ec1702_3440_1_6651 I A ec_h0 C n (ec1702_3440_1_6616 I A ec_h0 C n) ec1702_3440_1_1083 (nat_lit 32) (ec1702_3440_1_4347 I A ec_h0 C n ec1702_3440_1_195 (ec1702_3440_1_6616 I A ec_h0 C n) ec1702_3440_1_1858 (ec1702_3440_1_4627 I A ec_h0 C n))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 8756) ec1702_3440_1_321 (ec1702_3440_1_4046 I A ec_h0 C n) (Nat.add ec1702_3440_1_1550 ec1702_3440_1_1569) ec1702_3440_1_490 (ec1702_3440_1_6658 I A ec_h0 C n) (Nat.mul (nat_lit 2125) ec1702_3440_1_519) (Nat.mul (nat_lit 32) ec1702_3440_1_733) (ec1702_3440_1_4061 I A ec_h0 C n ec1702_3440_1_306 ec1702_3440_1_519 (nat_lit 2125) (ec1702_3440_1_6634 I A ec_h0 C n (nat_lit 1) ec1702_3440_1_306 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8756)) (ec1702_3440_1_4598 I A ec_h0 C n))) (ec1702_3440_1_4064 I A ec_h0 C n (ec1702_3440_1_6616 I A ec_h0 C n) ec1702_3440_1_733 (nat_lit 32) (ec1702_3440_1_6655 I A ec_h0 C n ec1702_3440_1_61 (ec1702_3440_1_6616 I A ec_h0 C n) ec1702_3440_1_732 (ec1702_3440_1_6611 I A ec_h0 C n))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec1702_3440_1_5421 I A ec_h0 ec_h2 C n H h (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec1702_3440_1_6618 I A ec_h0 C n) ec1702_3440_1_1456 Bool.true (nat_lit 31) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec1702_3440_1_6618 I A ec_h0 C n) (ec1702_3440_1_6583 I A C) (ec1702_3440_1_6616 I A ec_h0 C n) ec1702_3440_1_916 ec1702_3440_1_725 (ec1702_3440_1_6655 I A ec_h0 C n ec1702_3440_1_278 (ec1702_3440_1_6583 I A C) (ec1702_3440_1_4002 I A ec_h0 C n) (ec1702_3440_1_4058 I A ec_h0 C n)) (ec1702_3440_1_6634 I A ec_h0 C n ec1702_3440_1_61 (ec1702_3440_1_6616 I A ec_h0 C n) ec1702_3440_1_732 (ec1702_3440_1_6611 I A ec_h0 C n)) (ec1702_3440_1_6672 I A ec_h0 ec_h2 C n H h h_1)))))) (ec1702_3440_1_6665 I A ec_h0 C n ec1702_3440_1_2245 Bool.false (nat_lit 31) (ec1702_3440_1_4875 I A ec_h0 C n (ec1702_3440_1_6675 I A ec_h0 ec_h2 C n H h h_1)))))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6677 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → Not (ec1702_3440_1_18 (ec1702_3440_1_3956 I A ec_h0 C n) (ec1702_3440_1_1420 I A C)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) (ec1702_3440_1_6624 I A ec_h0 C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 1) (ec1702_3440_1_6642 I A ec_h0 C n)) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) (h_1 : Not (ec1702_3440_1_18 (ec1702_3440_1_3956 I A ec_h0 C n) (ec1702_3440_1_1420 I A C))) ↦ ec1702_3440_1_300 (ec1702_3440_1_6624 I A ec_h0 C n) (ec1702_3440_1_6642 I A ec_h0 C n) (ec1702_3440_1_6674 I A ec_h0 ec_h2 C n H h h_1) (ec1702_3440_1_5176 I A ec_h0 C n (ec1702_3440_1_6625 I A ec_h0 C n ec1702_3440_1_4136 ec1702_3440_1_4260 Bool.true Bool.true (ec1702_3440_1_6625 I A ec_h0 C n ec1702_3440_1_3267 ec1702_3440_1_4001 Bool.true Bool.false (ec1702_3440_1_6625 I A ec_h0 C n ec1702_3440_1_2918 ec1702_3440_1_1646 Bool.true Bool.true (ec1702_3440_1_6617 I A ec_h0 C n ec1702_3440_1_2864 Bool.true (nat_lit 2) (ec1702_3440_1_5443 I A ec_h0 C n (ec1702_3440_1_6671 I A ec_h0 C n h_1))) (ec1702_3440_1_5359 I A ec_h0 C n)) (ec1702_3440_1_6311 I A ec_h0 ec_h2 C n H h)) (ec1702_3440_1_6425 I A ec_h0 C n (ec1702_3440_1_6625 I A ec_h0 C n ec1702_3440_1_2855 ec1702_3440_1_3573 Bool.true Bool.true (ec1702_3440_1_6617 I A ec_h0 C n ec1702_3440_1_2806 Bool.true (nat_lit 6) (ec1702_3440_1_5554 I A ec_h0 C n (ec1702_3440_1_6666 I A ec_h0 C n ec1702_3440_1_420 (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (ec1702_3440_1_6613 I A ec_h0 C n ec1702_3440_1_420) (ec1702_3440_1_6607 I A ec_h0 C n) ec1702_3440_1_1715 (ec1702_3440_1_301 (ec1702_3440_1_6624 I A ec_h0 C n) ec1702_3440_1_306 (ec1702_3440_1_6674 I A ec_h0 ec_h2 C n H h h_1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 16820) ec1702_3440_1_597 (ec1702_3440_1_4045 I A ec_h0 C n) (Nat.add ec1702_3440_1_2254 ec1702_3440_1_2275) ec1702_3440_1_1715 (ec1702_3440_1_6607 I A ec_h0 C n) (Nat.add ec1702_3440_1_982 ec1702_3440_1_1220) (ec1702_3440_1_648 ec1702_3440_1_373) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec1702_3440_1_6668 I A ec_h0 C n) ec1702_3440_1_493 ec1702_3440_1_1364 ec1702_3440_1_982 ec1702_3440_1_1220 (ec1702_3440_1_6627 I A ec_h0 C n ec1702_3440_1_50 ec1702_3440_1_493 ec1702_3440_1_838 (ec1702_3440_1_6648 I A ec_h0 C n)) (ec1702_3440_1_6670 I A ec_h0 C n ec1702_3440_1_1342 ec1702_3440_1_1126 (nat_lit 64) (ec1702_3440_1_6627 I A ec_h0 C n ec1702_3440_1_199 ec1702_3440_1_1342 ec1702_3440_1_1422 (ec1702_3440_1_6657 I A ec_h0 C n)))) (ec1702_3440_1_6646 I A ec_h0 C n ec1702_3440_1_373 (ec1702_3440_1_6607 I A ec_h0 C n) ec1702_3440_1_2331 (ec1702_3440_1_6643 I A ec_h0 C n)) (nat_lit 31) (@Eq.refl.{1} Bool Bool.true) (ec1702_3440_1_6600 I A ec_h0 C n ec1702_3440_1_2254 ec1702_3440_1_2275 Bool.false Bool.true (ec1702_3440_1_6600 I A ec_h0 C n ec1702_3440_1_1238 ec1702_3440_1_1640 Bool.false Bool.false (ec1702_3440_1_6630 I A ec_h0 C n ec1702_3440_1_1111 Bool.false (nat_lit 31) (ec1702_3440_1_6652 I A ec_h0 C n ec1702_3440_1_493 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec1702_3440_1_914 (nat_lit 0) (ec1702_3440_1_6646 I A ec_h0 C n ec1702_3440_1_50 ec1702_3440_1_493 ec1702_3440_1_838 (ec1702_3440_1_6648 I A ec_h0 C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec1702_3440_1_6668 I A ec_h0 C n)) ec1702_3440_1_870)) (ec1702_3440_1_6630 I A ec_h0 C n ec1702_3440_1_1541 Bool.false (nat_lit 2047) (ec1702_3440_1_6652 I A ec_h0 C n ec1702_3440_1_1342 ec1702_3440_1_306 ec1702_3440_1_1045 ec1702_3440_1_689 (ec1702_3440_1_6646 I A ec_h0 C n ec1702_3440_1_199 ec1702_3440_1_1342 ec1702_3440_1_1422 (ec1702_3440_1_6657 I A ec_h0 C n)) (ec1702_3440_1_6610 I A ec_h0 C n) ec1702_3440_1_2585))) (ec1702_3440_1_6600 I A ec_h0 C n ec1702_3440_1_1749 ec1702_3440_1_1151 Bool.true Bool.true (ec1702_3440_1_6605 I A ec_h0 C n ec1702_3440_1_475 (ec1702_3440_1_6650 I A ec_h0 C n) ec1702_3440_1_1013 ec1702_3440_1_1248 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec1702_3440_1_6668 I A ec_h0 C n) ec1702_3440_1_306 ec1702_3440_1_675 (nat_lit 2093) (ec1702_3440_1_6646 I A ec_h0 C n (nat_lit 1) ec1702_3440_1_306 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16820)) (ec1702_3440_1_4622 I A ec_h0 C n))) (ec1702_3440_1_6670 I A ec_h0 C n (ec1702_3440_1_6607 I A ec_h0 C n) ec1702_3440_1_1211 (nat_lit 32) (ec1702_3440_1_6627 I A ec_h0 C n ec1702_3440_1_373 (ec1702_3440_1_6607 I A ec_h0 C n) ec1702_3440_1_2331 (ec1702_3440_1_6643 I A ec_h0 C n))) (ec1702_3440_1_6676 I A ec_h0 ec_h2 C n H h h_1)) (ec1702_3440_1_6630 I A ec_h0 C n ec1702_3440_1_966 Bool.true (nat_lit 44) (ec1702_3440_1_6605 I A ec_h0 C n OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec1702_3440_1_306 (nat_lit 0) ec1702_3440_1_689 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec1702_3440_1_6668 I A ec_h0 C n)) (ec1702_3440_1_6610 I A ec_h0 C n) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))))))))) (ec1702_3440_1_6431 I A ec_h0 ec_h2 C n H h)))))

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_ChartBound
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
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

@[reducible] noncomputable def ec97860_945_1_0 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2596465346753247938176445455728640) (nat_lit 1)

@[reducible] noncomputable def ec97860_945_1_12 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1040) (nat_lit 1)

end

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts
end


