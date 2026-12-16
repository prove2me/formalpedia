-- Prove2me | Definitions.hex_a7.hex_ea.Def_OAIQ844VE347
-- name    : OAIQ844VE347
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T20:59:04.030846+00:00
-- url     : https://prove2.me/theorems/a7ea1616-502b-5e5f-abb1-a4ab1c70f875
-- title:
--   Definitions bundle OAIQ844VE347 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 105 declarations of OpenAI's Lean: 30 definitions and 75 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_6895_1_73`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_3695`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_3716`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_3730`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_3757`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_3764`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_3812`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_3815`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_3819`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_3827`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_3837`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_3866`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_3869`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_3875`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_3897`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_3970`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_3979`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_3986`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_3988`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_3992`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_4002`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_4005`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_4024`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_4026`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_4072`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_4091`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_4096`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_4156`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_4254`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_4274`.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_ChartBound`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ChartBound.lean), [`EffectiveVojta_Jacobian_GluingCorrection`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/GluingCorrection.lean), [`EffectiveVojta_Jacobian_ShortRows`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ShortRows.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE333`, `OAIQ844VE334`, `OAIQ844VE335`, `OAIQ844VE336` and `OAIQ844VE339` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE359`, `OAIQ844VE360`, `OAIQ844VE361`, `OAIQ844VE362`, `OAIQ844VE363`, `OAIQ844VE364` and `OAIQ844VE365`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Division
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
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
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
import Mathlib.Analysis.RCLike.Extend
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Finsupp.Option
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Sym.Card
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
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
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
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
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
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.ProxyType
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_84.hex_d0.Def_OAIQ844VE333
import Definitions.hex_50.hex_88.Def_OAIQ844VE334
import Definitions.hex_09.hex_77.Def_OAIQ844VE335
import Definitions.hex_9b.hex_55.Def_OAIQ844VE336
import Definitions.hex_27.hex_a9.Def_OAIQ844VE339

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_ChartBound
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderZ _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0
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
theorem ec97860_2686_1_2259 :
    ∀ (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1384 n) (Nat.add ec97860_2686_1_913 ec97860_2686_1_955) (Bool.or Bool.false Bool.false) :=
  fun (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c)))) ↦ ec97860_2686_1_1782 n (ec97860_2686_1_2113 n (ec97860_2686_1_2117 (ec97860_2686_1_1781 (ec97860_2686_1_2116 (ec97860_2686_1_432 ec97860_2686_1_1237 (Nat.add ec97860_2686_1_1043 ec97860_2686_1_1701) ec97860_2686_1_259 ec97860_2686_1_168 ec97860_2686_1_657 (Nat.mul (nat_lit 128) ec97860_2686_1_523) (ec97860_2686_1_1419 ec97860_2686_1_160 ec97860_2686_1_643 (nat_lit 425) (ec97860_2686_1_1367 ec97860_2686_1_51 ec97860_2686_1_160 ec97860_2686_1_344 ec97860_2686_1_1923)) (ec97860_2686_1_1390 ec97860_2686_1_94 ec97860_2686_1_523 (nat_lit 128) (ec97860_2686_1_1329 (nat_lit 1) ec97860_2686_1_94 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3236)) ec97860_2686_1_2001)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (ec97860_2686_1_1408 ec97860_2686_1_1043 ec97860_2686_1_1701 Bool.false Bool.false (ec97860_2686_1_1380 ec97860_2686_1_975 Bool.false (nat_lit 127) (ec97860_2686_1_1374 ec97860_2686_1_160 ec97860_2686_1_85 ec97860_2686_1_615 ec97860_2686_1_676 ec97860_2686_1_2002 (ec97860_2686_1_1367 ec97860_2686_1_103 ec97860_2686_1_85 ec97860_2686_1_772 ec97860_2686_1_1837) ec97860_2686_1_1798)) (ec97860_2686_1_1408 ec97860_2686_1_1108 ec97860_2686_1_1298 Bool.false Bool.false (ec97860_2686_1_1374 ec97860_2686_1_280 ec97860_2686_1_177 ec97860_2686_1_688 ec97860_2686_1_761 (ec97860_2686_1_1390 ec97860_2686_1_160 ec97860_2686_1_615 (nat_lit 297) ec97860_2686_1_2002) (ec97860_2686_1_1419 ec97860_2686_1_83 ec97860_2686_1_739 (nat_lit 128) (ec97860_2686_1_1367 ec97860_2686_1_182 ec97860_2686_1_83 ec97860_2686_1_1010 ec97860_2686_1_1343)) ec97860_2686_1_2162) (ec97860_2686_1_1380 ec97860_2686_1_1265 Bool.false (nat_lit 127) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec97860_2686_1_1354 ec97860_2686_1_511 ec97860_2686_1_94 ec97860_2686_1_1088 ec97860_2686_1_508 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM ec97860_2686_1_1354 ec97860_2686_1_178 ec97860_2686_1_83 ec97860_2686_1_713 ec97860_2686_1_730 (ec97860_2686_1_1390 ec97860_2686_1_85 ec97860_2686_1_656 (nat_lit 1) (ec97860_2686_1_1329 ec97860_2686_1_103 ec97860_2686_1_85 ec97860_2686_1_772 ec97860_2686_1_1837)) (ec97860_2686_1_1329 ec97860_2686_1_182 ec97860_2686_1_83 ec97860_2686_1_1010 ec97860_2686_1_1343)) (ec97860_2686_1_1367 (nat_lit 1) ec97860_2686_1_94 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3236)) ec97860_2686_1_2001) ec97860_2686_1_559)))))) ec97860_2686_1_2104))) (ec97860_2686_1_2148 n c H I A ec_h0 ec_h2 C h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2284 :
    ∀ (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c))) → @LE.le.{0} Real Real.instLE ec97860_2686_1_259 (ec97860_2686_1_113 n) :=
  fun (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c)))) ↦ ec97860_2686_1_2119 n (ec97860_2686_1_2259 n c H I A ec_h0 ec_h2 C h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2300 :
    ∀ (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1331 n) (Nat.add ec97860_2686_1_440 ec97860_2686_1_679) Bool.false :=
  fun (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c)))) ↦ ec97860_2686_1_2109 n (ec97860_2686_1_2284 n c H I A ec_h0 ec_h2 C h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2306 :
    ∀ (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1331 n) (Nat.mul (Nat.succ (nat_lit 9)) ec97860_2686_1_924) Bool.false :=
  fun (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c)))) ↦ ec97860_2686_1_1682 n (ec97860_2686_1_2300 n c H I A ec_h0 ec_h2 C h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2311 :
    ∀ (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1331 n) ec97860_2686_1_1000 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1331 n) (Nat.add ec97860_2686_1_992 ec97860_2686_1_1000) (Bool.or Bool.false Bool.false) :=
  fun (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c)))) ↦ ec97860_2686_1_1797 n (ec97860_2686_1_2306 n c H I A ec_h0 ec_h2 C h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2332 :
    ∀ (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1331 n) (Nat.add ec97860_2686_1_992 ec97860_2686_1_1000) (Bool.or Bool.false Bool.false) :=
  fun (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c)))) ↦ ec97860_2686_1_2311 n c H I A ec_h0 ec_h2 C h (ec97860_2686_1_2107 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2351 :
    ∀ (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c))) → @LE.le.{0} Real Real.instLE ec97860_2686_1_244 (ec97860_2686_1_802 n) :=
  fun (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c)))) ↦ ec97860_2686_1_2126 n (ec97860_2686_1_2332 n c H I A ec_h0 ec_h2 C h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2362 :
    ∀ (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1512 n I A C) (Nat.add ec97860_2686_1_426 ec97860_2686_1_623) Bool.false :=
  fun (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c)))) ↦ ec97860_2686_1_2127 n I A C (ec97860_2686_1_2351 n c H I A ec_h0 ec_h2 C h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2363 :
    ∀ (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1512 n I A C) ec97860_2686_1_951 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1512 n I A C) (Nat.add ec97860_2686_1_854 ec97860_2686_1_951) (Bool.or Bool.false Bool.false) :=
  fun (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c)))) ↦ ec97860_2686_1_1790 n I A C (ec97860_2686_1_2362 n c H I A ec_h0 ec_h2 C h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2381 :
    ∀ (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1512 n I A C) (Nat.add ec97860_2686_1_854 ec97860_2686_1_951) (Bool.or Bool.false Bool.false) :=
  fun (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c)))) ↦ ec97860_2686_1_2363 n c H I A ec_h0 ec_h2 C h (ec97860_2686_1_2153 n c H I A ec_h0 ec_h2 C h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2388 :
    ∀ (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c))) → @LE.le.{0} Real Real.instLE ec97860_2686_1_244 (ec97860_2686_1_490 I A C) :=
  fun (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c)))) ↦ ec97860_2686_1_2121 n I A C (ec97860_2686_1_2381 n c H I A ec_h0 ec_h2 C h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2395 :
    ∀ (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1552 I A C) (Nat.add ec97860_2686_1_517 ec97860_2686_1_678) Bool.false :=
  fun (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c)))) ↦ ec97860_2686_1_2122 I A C (ec97860_2686_1_2388 n c H I A ec_h0 ec_h2 C h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2396 :
    ∀ (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1552 I A C) (Nat.mul (Nat.succ (nat_lit 19)) ec97860_2686_1_905) Bool.false :=
  fun (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c)))) ↦ ec97860_2686_1_1728 I A C (ec97860_2686_1_2395 n c H I A ec_h0 ec_h2 C h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2398 :
    ∀ (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1552 I A C) ec97860_2686_1_987 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1552 I A C) (Nat.add ec97860_2686_1_989 ec97860_2686_1_987) (Bool.or Bool.false Bool.false) :=
  fun (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c)))) ↦ ec97860_2686_1_1809 I A C (ec97860_2686_1_2396 n c H I A ec_h0 ec_h2 C h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2405 :
    ∀ (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1552 I A C) (Nat.add ec97860_2686_1_989 ec97860_2686_1_987) (Bool.or Bool.false Bool.false) :=
  fun (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c)))) ↦ ec97860_2686_1_2398 n c H I A ec_h0 ec_h2 C h (ec97860_2686_1_2120 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2414 :
    ∀ (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c))) → @LE.le.{0} Real Real.instLE ec97860_2686_1_239 (ec97860_2686_1_939 I A C) :=
  fun (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c)))) ↦ ec97860_2686_1_2132 I A C (ec97860_2686_1_2405 n c H I A ec_h0 ec_h2 C h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2420 :
    ∀ (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1685 I A C) (Nat.add ec97860_2686_1_474 ec97860_2686_1_606) Bool.false :=
  fun (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c)))) ↦ ec97860_2686_1_1698 I A C ec97860_2686_1_239 (ec97860_2686_1_939 I A C) ec97860_2686_1_474 ec97860_2686_1_606 (ec97860_2686_1_1695 I A C ec97860_2686_1_160 ec97860_2686_1_390 (nat_lit 10625) (ec97860_2686_1_1681 I A C (nat_lit 1) ec97860_2686_1_160 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5456384)) (ec97860_2686_1_2059 I A C))) (ec97860_2686_1_1696 I A C (ec97860_2686_1_897 I A C) ec97860_2686_1_536 (nat_lit 16) (ec97860_2686_1_1684 I A C ec97860_2686_1_67 (ec97860_2686_1_897 I A C) ec97860_2686_1_518 (ec97860_2686_1_1936 I A C))) (ec97860_2686_1_2414 n c H I A ec_h0 ec_h2 C h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2422 :
    ∀ (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1685 I A C) (Nat.mul (Nat.succ (nat_lit 127)) ec97860_2686_1_867) Bool.false :=
  fun (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c)))) ↦ ec97860_2686_1_1699 I A C ec97860_2686_1_867 Bool.false (nat_lit 127) (ec97860_2686_1_2420 n c H I A ec_h0 ec_h2 C h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2474 :
    ∀ (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1685 I A C) (Nat.add ec97860_2686_1_1002 ec97860_2686_1_949) (Bool.or Bool.false Bool.false) :=
  fun (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c)))) ↦ ec97860_2686_1_2285 I A C (ec97860_2686_1_2422 n c H I A ec_h0 ec_h2 C h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2475 :
    ∀ (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1685 I A C) ec97860_2686_1_1222 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1685 I A C) (Nat.add ec97860_2686_1_1482 ec97860_2686_1_1222) (Bool.or Bool.false Bool.true) :=
  fun (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c)))) ↦ ec97860_2686_1_1692 I A C ec97860_2686_1_1482 ec97860_2686_1_1222 Bool.false Bool.true (ec97860_2686_1_2474 n c H I A ec_h0 ec_h2 C h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2483 :
    ∀ (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c))) → Not (@LE.le.{0} Real Real.instLE ec97860_2686_1_876 (ec97860_2686_1_842 I A C)) → False :=
  fun (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c)))) (h_1 : Not (@LE.le.{0} Real Real.instLE ec97860_2686_1_876 (ec97860_2686_1_842 I A C))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 5456384) ec97860_2686_1_219 (ec97860_2686_1_1617 I A C) (Nat.add ec97860_2686_1_1482 ec97860_2686_1_1222) (ec97860_2686_1_2475 n c H I A ec_h0 ec_h2 C h (ec97860_2686_1_1692 I A C ec97860_2686_1_648 ec97860_2686_1_953 Bool.true Bool.true (ec97860_2686_1_2480 I A C ec97860_2686_1_514 Bool.true (nat_lit 1291919) (ec97860_2686_1_2482 I A C OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec97860_2686_1_160 (nat_lit 0) ec97860_2686_1_351 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec97860_2686_1_1685 I A C)) (ec97860_2686_1_2091 I A C) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec97860_2686_1_2480 I A C ec97860_2686_1_861 Bool.true (nat_lit 2047) (ec97860_2686_1_2482 I A C (ec97860_2686_1_2481 I A C) ec97860_2686_1_901 ec97860_2686_1_549 ec97860_2686_1_583 (ec97860_2686_1_1681 I A C ec97860_2686_1_67 (ec97860_2686_1_2481 I A C) ec97860_2686_1_518 (ec97860_2686_1_1936 I A C)) (ec97860_2686_1_1684 I A C ec97860_2686_1_154 ec97860_2686_1_901 (ec97860_2686_1_1210 I A C) (ec97860_2686_1_1686 I A C)) (ec97860_2686_1_891 I A C ec97860_2686_1_876 (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe ec97860_2686_1_876 (ec97860_2686_1_842 I A C) h_1) (ec97860_2686_1_2139 n c H I A ec_h0 ec_h2 C h)))))) (@Eq.refl.{1} Bool Bool.true)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2484 :
    ∀ (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c))) → @LE.le.{0} Real Real.instLE ec97860_2686_1_876 (ec97860_2686_1_842 I A C) :=
  fun (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c)))) ↦ @Classical.byContradiction (@LE.le.{0} Real Real.instLE ec97860_2686_1_876 (ec97860_2686_1_842 I A C)) (ec97860_2686_1_2483 n c H I A ec_h0 ec_h2 C h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2485 :
    ∀ (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.EffectiveVojta.Jacobian.NoSeed → @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c))) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) c → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec97860_2686_1_1261 n c) → @LE.le.{0} Real Real.instLE (ec97860_2686_1_1261 n c) (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 60) (instOfNatNat (nat_lit 60))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (ec97860_2686_1_842 I A C) c))) → @LE.le.{0} Real Real.instLE (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 60) (instOfNatNat (nat_lit 60))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (ec97860_2686_1_842 I A C) c)) H → Not (OAI.NumberTheory.EffectiveVojta.Jacobian.Seed (ec97860_2686_1_842 I A C) (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (ec97860_2686_1_842 I A C)) (ec97860_2686_1_1261 n c) H c) :=
  fun (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (no : OAI.NumberTheory.EffectiveVojta.Jacobian.NoSeed) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c)))) ↦ no (ec97860_2686_1_842 I A C) c (ec97860_2686_1_1261 n c) H (ec97860_2686_1_2484 n c H I A ec_h0 ec_h2 C h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2486 :
    ∀ (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.EffectiveVojta.Jacobian.NoSeed → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) c → @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c))) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec97860_2686_1_1261 n c) → @LE.le.{0} Real Real.instLE (ec97860_2686_1_1261 n c) (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 60) (instOfNatNat (nat_lit 60))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (ec97860_2686_1_842 I A C) c))) → @LE.le.{0} Real Real.instLE (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 60) (instOfNatNat (nat_lit 60))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (ec97860_2686_1_842 I A C) c)) H → Not (OAI.NumberTheory.EffectiveVojta.Jacobian.Seed (ec97860_2686_1_842 I A C) (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (ec97860_2686_1_842 I A C)) (ec97860_2686_1_1261 n c) H c) :=
  fun (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (no : OAI.NumberTheory.EffectiveVojta.Jacobian.NoSeed) (hc : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) c) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c)))) ↦ ec97860_2686_1_2485 n c H I A ec_h0 ec_h2 C no h hc

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2489 :
    ∀ (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.EffectiveVojta.Jacobian.NoSeed → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) c → @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c))) → @LE.le.{0} Real Real.instLE (ec97860_2686_1_1261 n c) (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 60) (instOfNatNat (nat_lit 60))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (ec97860_2686_1_842 I A C) c))) → @LE.le.{0} Real Real.instLE (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 60) (instOfNatNat (nat_lit 60))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (ec97860_2686_1_842 I A C) c)) H → Not (OAI.NumberTheory.EffectiveVojta.Jacobian.Seed (ec97860_2686_1_842 I A C) (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (ec97860_2686_1_842 I A C)) (ec97860_2686_1_1261 n c) H c) :=
  fun (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (no : OAI.NumberTheory.EffectiveVojta.Jacobian.NoSeed) (hc : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) c) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c)))) ↦ ec97860_2686_1_2486 n c H I A ec_h0 ec_h2 C no hc h (@Iff.mpr (@LE.le.{0} Real (@Preorder.toLE.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) ec97860_2686_1_770 (ec97860_2686_1_81 (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real (@GroupWithZero.toDivInvMonoid.{0} Real ec97860_2686_1_229))) ec97860_2686_1_769 (ec97860_2686_1_726 n c))) (@LE.le.{0} Real (@Preorder.toLE.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) ec97860_2686_1_770 (ec97860_2686_1_726 n c)) (@one_div_nonneg.{0} Real ec97860_2686_1_229 Real.partialOrder ec97860_2686_1_852 (ec97860_2686_1_726 n c)) (@ec97860_2686_1_2 ec97860_2686_1_770 ec97860_2686_1_160 (ec97860_2686_1_726 n c) (@zero_le_one.{0} Real ec97860_2686_1_702 Real.instOne ec97860_2686_1_34 Real.instZeroLEOneClass) (ec97860_2686_1_1165 n c H I A ec_h0 ec_h2 C hc h)))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2490 :
    ∀ (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.EffectiveVojta.Jacobian.NoSeed → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) c → @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c))) → @Eq.{1} Nat (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.m I A C) (@Nat.ceil.{0} Real Real.semiring Real.partialOrder (@FloorRing.toFloorSemiring.{0} Real Real.instRing Real.linearOrder Real.instFloorRing) (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 6) (instOfNatNat (nat_lit 6))) n)) → @LE.le.{0} Real Real.instLE (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 60) (instOfNatNat (nat_lit 60))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (ec97860_2686_1_842 I A C) c)) H → Not (OAI.NumberTheory.EffectiveVojta.Jacobian.Seed (ec97860_2686_1_842 I A C) (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (ec97860_2686_1_842 I A C)) (ec97860_2686_1_1261 n c) H c) :=
  fun (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (no : OAI.NumberTheory.EffectiveVojta.Jacobian.NoSeed) (hc : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) c) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c)))) (hm : @Eq.{1} Nat (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.m I A C) (@Nat.ceil.{0} Real Real.semiring Real.partialOrder (@FloorRing.toFloorSemiring.{0} Real Real.instRing Real.linearOrder Real.instFloorRing) (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 6) (instOfNatNat (nat_lit 6))) n))) ↦ ec97860_2686_1_2489 n c H I A ec_h0 ec_h2 C no hc h (@one_div_le_one_div_of_le.{0} Real ec97860_2686_1_52 Real.partialOrder ec97860_2686_1_852 (ec97860_2686_1_1183 c I A C) (ec97860_2686_1_726 n c) (Real.exp_pos (Real.exp (Real.exp (Real.exp (Real.exp (Real.exp (Real.exp (Real.exp (Real.exp (Real.exp (Real.exp (Real.exp (Real.exp (Real.exp (Real.exp (Real.exp (Real.exp (Real.exp (Real.exp (Real.exp (Real.exp (Real.exp (Real.exp (Real.exp (Real.exp (Real.exp (Real.exp (Real.exp (Real.exp (Real.exp (Real.exp (Real.exp (Real.exp (Real.exp (Real.exp (Real.exp (Real.exp (Real.exp (Real.exp (Real.exp (Real.exp (Real.exp (Real.exp (Real.exp (Real.exp (Real.exp (Real.exp (Real.exp (Real.exp (Real.exp (Real.exp (Real.exp (Real.exp (Real.exp (Real.exp (Real.exp (Real.exp (Real.exp (Real.exp (Real.exp (ec97860_2686_1_1039 c I A C))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (ec97860_2686_1_2086 n c H I A ec_h0 ec_h2 C hc h hm))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2492 :
    ∀ (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.EffectiveVojta.Jacobian.NoSeed → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) c → @LE.le.{0} Real Real.instLE (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c)) H → @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c))) → @Eq.{1} Nat (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.m I A C) (@Nat.ceil.{0} Real Real.semiring Real.partialOrder (@FloorRing.toFloorSemiring.{0} Real Real.instRing Real.linearOrder Real.instFloorRing) (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 6) (instOfNatNat (nat_lit 6))) n)) → Not (OAI.NumberTheory.EffectiveVojta.Jacobian.Seed (ec97860_2686_1_842 I A C) (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (ec97860_2686_1_842 I A C)) (ec97860_2686_1_1261 n c) H c) :=
  fun (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (no : OAI.NumberTheory.EffectiveVojta.Jacobian.NoSeed) (hc : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) c) (hH : @LE.le.{0} Real Real.instLE (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c)) H) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c)))) (hm : @Eq.{1} Nat (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.m I A C) (@Nat.ceil.{0} Real Real.semiring Real.partialOrder (@FloorRing.toFloorSemiring.{0} Real Real.instRing Real.linearOrder Real.instFloorRing) (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 6) (instOfNatNat (nat_lit 6))) n))) ↦ ec97860_2686_1_2490 n c H I A ec_h0 ec_h2 C no hc h hm (@ec97860_2686_1_2 (ec97860_2686_1_1183 c I A C) (ec97860_2686_1_726 n c) H (ec97860_2686_1_2086 n c H I A ec_h0 ec_h2 C hc h hm) hH)

end

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_GluingCorrection
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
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
@[reducible] noncomputable def ec73929_6895_1_73 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → Fact (Nat.Prime p) → (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) → @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → OAI.NumberTheory.ABC.Witt.W.{0} p (ec73929_6895_1_39 B K H a) (ZMod p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.center (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) p (ec73929_6895_1_39 B K H a) ec_h0

end Augmented

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_ShortRows
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Augmenting the seed label with short rows

Use all monomials up to the elimination degree bound to index the rows.
Adjoin the digit base `θ` and all row entries to the seed label. Each
monomial value is multiplied by the seed's auxiliary factor `b`, and
the congruences use the modulus `θ^L * d`.

We construct a target and small lifts satisfying these equations. The
bounds on row length give a degree saving relative to `θ^L * d` even
when `b` is large.
-/

noncomputable section
namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation

open Real (exp log)
open Fintype (card)
open OAI.NumberTheory.Transcendence.PolyAction

/-! ## Setting -/

variable {A D κ H c B K : ℝ} (S : SeedData A D κ H c)

variable (g : Setup A D κ H c B K)

/-! ## Monomial estimates -/

include g

/-! ## Target -/

omit g in
theorem ec27162_8072_1_2830 :
    ∀ (H B K : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2804 H B K) ec27162_8072_1_1179 ec27162_8072_1_1459 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2804 H B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec27162_8072_1_1179) (Nat.mul n ec27162_8072_1_1459) :=
  fun (H B K : Real) ↦ ec27162_8072_1_2810 H B K ec27162_8072_1_1179 ec27162_8072_1_1459

omit g in
theorem ec27162_8072_1_2947 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero K :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero B K (ec27162_8072_1_2946 A D κ H c B K g) (ec27162_8072_1_822 A D κ H c B K g)

omit g in
theorem ec27162_8072_1_2997 :
    ∀ (H B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2804 H B K) (Nat.mul (Nat.succ (nat_lit 249)) ec27162_8072_1_2329) Bool.false :=
  fun (H B K : Real) ↦ ec27162_8072_1_2809 H B K ec27162_8072_1_2329 Bool.false (nat_lit 249) (ec27162_8072_1_2813 H B K ec27162_8072_1_1200 ec27162_8072_1_277 ec27162_8072_1_1529 ec27162_8072_1_1969 (ec27162_8072_1_2808 H B K ec27162_8072_1_1179 ec27162_8072_1_1466 (nat_lit 594) (ec27162_8072_1_2986 H B K)) (ec27162_8072_1_2810 H B K ec27162_8072_1_147 ec27162_8072_1_1909 (nat_lit 256) (ec27162_8072_1_2806 H B K ec27162_8072_1_1284 ec27162_8072_1_147 (ec27162_8072_1_2766 H B K) (ec27162_8072_1_2803 H B K))) ec27162_8072_1_797)

omit g in
theorem ec27162_8072_1_3002 :
    ∀ (H B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2804 H B K) ec27162_8072_1_2660 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2804 H B K) (Nat.add ec27162_8072_1_2603 ec27162_8072_1_2660) (Bool.or Bool.false Bool.false) :=
  fun (H B K : Real) ↦ ec27162_8072_1_2815 H B K ec27162_8072_1_2603 ec27162_8072_1_2660 Bool.false Bool.false (ec27162_8072_1_2809 H B K ec27162_8072_1_2598 Bool.false (nat_lit 6399) (ec27162_8072_1_2814 H B K ec27162_8072_1_619 ec27162_8072_1_148 ec27162_8072_1_2408 ec27162_8072_1_1826 (ec27162_8072_1_2818 H B K ec27162_8072_1_249 ec27162_8072_1_141 ec27162_8072_1_1833 ec27162_8072_1_1856 (ec27162_8072_1_2808 H B K ec27162_8072_1_137 ec27162_8072_1_1774 (nat_lit 10) (ec27162_8072_1_2805 H B K ec27162_8072_1_1176 ec27162_8072_1_137 (ec27162_8072_1_2697 H B K) (ec27162_8072_1_2961 H B K))) (ec27162_8072_1_2805 H B K ec27162_8072_1_1268 ec27162_8072_1_141 (ec27162_8072_1_2752 H B K) (ec27162_8072_1_2921 H B K))) (ec27162_8072_1_2806 H B K ec27162_8072_1_1210 ec27162_8072_1_148 (ec27162_8072_1_2736 H B K) (ec27162_8072_1_2952 H B K)) ec27162_8072_1_782))

omit g in
theorem ec27162_8072_1_3007 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2804 H B K) (Nat.add ec27162_8072_1_1750 ec27162_8072_1_1679) Bool.false :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_2813 H B K ec27162_8072_1_1536 (ec27162_8072_1_109 B) ec27162_8072_1_1750 ec27162_8072_1_1679 (ec27162_8072_1_2805 H B K ec27162_8072_1_1121 ec27162_8072_1_1536 (ec27162_8072_1_2629 H B K) (ec27162_8072_1_2966 H B K)) (ec27162_8072_1_2806 H B K ec27162_8072_1_955 (ec27162_8072_1_109 B) (ec27162_8072_1_2515 H B K) (ec27162_8072_1_2972 H B K)) (ec27162_8072_1_2945 A D κ H c B K g)

omit g in
theorem ec27162_8072_1_3008 :
    ∀ (H B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2804 H B K) ec27162_8072_1_2170 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2804 H B K) (Nat.add ec27162_8072_1_2343 ec27162_8072_1_2170) (Bool.or Bool.false Bool.true) :=
  fun (H B K : Real) ↦ ec27162_8072_1_2815 H B K ec27162_8072_1_2343 ec27162_8072_1_2170 Bool.false Bool.true (ec27162_8072_1_2997 H B K)

omit g in
theorem ec27162_8072_1_3013 :
    ∀ (H B K : Real), @Eq.{1} Real ec27162_8072_1_137 ec27162_8072_1_1179 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2804 H B K) (Nat.add ec27162_8072_1_1466 ec27162_8072_1_1772) Bool.false :=
  fun (H B K : Real) ↦ ec27162_8072_1_2814 H B K ec27162_8072_1_1179 ec27162_8072_1_137 ec27162_8072_1_1466 ec27162_8072_1_1772 (ec27162_8072_1_2986 H B K) (ec27162_8072_1_2806 H B K ec27162_8072_1_1176 ec27162_8072_1_137 (ec27162_8072_1_2697 H B K) (ec27162_8072_1_2961 H B K))

omit g in
theorem ec27162_8072_1_3015 :
    ∀ (H B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2804 H B K) (Nat.add ec27162_8072_1_1466 ec27162_8072_1_1772) Bool.false :=
  fun (H B K : Real) ↦ ec27162_8072_1_3013 H B K (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false)

omit g in
theorem ec27162_8072_1_3021 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2804 H B K) (Nat.mul (Nat.succ (nat_lit 6399)) ec27162_8072_1_2320) Bool.false :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_2809 H B K ec27162_8072_1_2320 Bool.false (nat_lit 6399) (ec27162_8072_1_3007 A D κ H c B K g)

omit g in
theorem ec27162_8072_1_3022 :
    ∀ (H B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2804 H B K) (Nat.mul (Nat.succ (nat_lit 63999)) ec27162_8072_1_2279) Bool.false :=
  fun (H B K : Real) ↦ ec27162_8072_1_2809 H B K ec27162_8072_1_2279 Bool.false (nat_lit 63999) (ec27162_8072_1_3015 H B K)

omit g in
theorem ec27162_8072_1_3033 :
    ∀ (H B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2804 H B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_8072_1_109 B) (ec27162_8072_1_108 H))) (Nat.add ec27162_8072_1_1682 ec27162_8072_1_1571) :=
  fun (H B K : Real) ↦ ec27162_8072_1_2818 H B K (ec27162_8072_1_109 B) (ec27162_8072_1_108 H) ec27162_8072_1_1682 ec27162_8072_1_1571 (ec27162_8072_1_2805 H B K ec27162_8072_1_955 (ec27162_8072_1_109 B) (ec27162_8072_1_2515 H B K) (ec27162_8072_1_2972 H B K)) (ec27162_8072_1_2805 H B K ec27162_8072_1_522 (ec27162_8072_1_108 H) (ec27162_8072_1_2169 H K) (ec27162_8072_1_2980 H B K))

omit g in
theorem ec27162_8072_1_3035 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2804 H B K) ec27162_8072_1_2483 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2804 H B K) (Nat.add ec27162_8072_1_2332 ec27162_8072_1_2483) (Bool.or Bool.false Bool.false) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_2815 H B K ec27162_8072_1_2332 ec27162_8072_1_2483 Bool.false Bool.false (ec27162_8072_1_3021 A D κ H c B K g)

omit g in
theorem ec27162_8072_1_3044 :
    ∀ (H B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2804 H B K) (ec27162_8072_1_706 H B) ec27162_8072_1_1644 → @Eq.{1} Real (ec27162_8072_1_706 H B) (ec27162_8072_1_284 H B) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2804 H B K) (Nat.add ec27162_8072_1_2259 ec27162_8072_1_1644) Bool.false :=
  fun (H B K : Real) ↦ ec27162_8072_1_2814 H B K (ec27162_8072_1_284 H B) (ec27162_8072_1_706 H B) ec27162_8072_1_2259 ec27162_8072_1_1644 (ec27162_8072_1_3033 H B K)

omit g in
theorem ec27162_8072_1_3049 :
    ∀ (H B K : Real), @LE.le.{0} Real Real.instLE ec27162_8072_1_416 (ec27162_8072_1_111 K) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2804 H B K) (Nat.add ec27162_8072_1_1419 ec27162_8072_1_1711) Bool.false :=
  fun (H B K : Real) ↦ ec27162_8072_1_2813 H B K ec27162_8072_1_416 (ec27162_8072_1_111 K) ec27162_8072_1_1419 ec27162_8072_1_1711 (ec27162_8072_1_2805 H B K ec27162_8072_1_10 ec27162_8072_1_416 ec27162_8072_1_670 (ec27162_8072_1_2985 H B K)) (ec27162_8072_1_2806 H B K ec27162_8072_1_1066 (ec27162_8072_1_111 K) (ec27162_8072_1_2578 H B K) (ec27162_8072_1_2970 H B K))

omit g in
theorem ec27162_8072_1_3050 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2804 H B K) (Nat.add ec27162_8072_1_1419 ec27162_8072_1_1711) Bool.false :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_3049 H B K (ec27162_8072_1_1192 A D κ H c B K g)

omit g in
theorem ec27162_8072_1_3051 :
    ∀ (H B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2804 H B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_8072_1_108 H) (ec27162_8072_1_266 K)) (Nat.add ec27162_8072_1_1575 ec27162_8072_1_1611) :=
  fun (H B K : Real) ↦ ec27162_8072_1_2816 H B K (ec27162_8072_1_108 H) (ec27162_8072_1_266 K) ec27162_8072_1_1575 ec27162_8072_1_1611 (ec27162_8072_1_2806 H B K ec27162_8072_1_522 (ec27162_8072_1_108 H) (ec27162_8072_1_2169 H K) (ec27162_8072_1_2980 H B K)) (ec27162_8072_1_2806 H B K ec27162_8072_1_698 (ec27162_8072_1_266 K) (ec27162_8072_1_2300 H K) (ec27162_8072_1_2977 H B K))

omit g in
theorem ec27162_8072_1_3056 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2804 H B K) (Nat.mul (Nat.succ (nat_lit 6399)) ec27162_8072_1_2219) Bool.false :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_2809 H B K ec27162_8072_1_2219 Bool.false (nat_lit 6399) (ec27162_8072_1_3050 A D κ H c B K g)

omit g in
theorem ec27162_8072_1_3085 :
    ∀ (H B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2804 H B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_8072_1_928 H K) ec27162_8072_1_1216) (Nat.add ec27162_8072_1_1504 ec27162_8072_1_1525) :=
  fun (H B K : Real) ↦ ec27162_8072_1_2816 H B K (ec27162_8072_1_928 H K) ec27162_8072_1_1216 ec27162_8072_1_1504 ec27162_8072_1_1525 (ec27162_8072_1_2806 H B K ec27162_8072_1_308 (ec27162_8072_1_928 H K) ec27162_8072_1_1808 (ec27162_8072_1_2981 H B K)) (ec27162_8072_1_2830 H B K (nat_lit 1) (ec27162_8072_1_2987 H B K))

omit g in
theorem ec27162_8072_1_3111 :
    ∀ (H B K : Real), @Eq.{1} Real (ec27162_8072_1_706 H B) (ec27162_8072_1_284 H B) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2804 H B K) (Nat.add ec27162_8072_1_2259 ec27162_8072_1_1644) Bool.false :=
  fun (H B K : Real) ↦ ec27162_8072_1_3044 H B K (ec27162_8072_1_2806 H B K ec27162_8072_1_806 (ec27162_8072_1_706 H B) (ec27162_8072_1_2393 H K) (ec27162_8072_1_2976 H B K))

omit g in
theorem ec27162_8072_1_3116 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2804 H B K) (Nat.add ec27162_8072_1_2454 ec27162_8072_1_2249) (Bool.or Bool.false Bool.false) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_2815 H B K ec27162_8072_1_2454 ec27162_8072_1_2249 Bool.false Bool.false (ec27162_8072_1_2809 H B K ec27162_8072_1_2441 Bool.false (nat_lit 6399) (ec27162_8072_1_2814 H B K ec27162_8072_1_262 ec27162_8072_1_141 ec27162_8072_1_1963 ec27162_8072_1_1854 (ec27162_8072_1_2808 H B K ec27162_8072_1_147 ec27162_8072_1_1903 (nat_lit 10) (ec27162_8072_1_2805 H B K ec27162_8072_1_1284 ec27162_8072_1_147 (ec27162_8072_1_2766 H B K) (ec27162_8072_1_2803 H B K))) (ec27162_8072_1_2806 H B K ec27162_8072_1_1268 ec27162_8072_1_141 (ec27162_8072_1_2752 H B K) (ec27162_8072_1_2921 H B K)) ec27162_8072_1_401)) (ec27162_8072_1_3056 A D κ H c B K g)

omit g in
theorem ec27162_8072_1_3120 :
    ∀ (H B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2804 H B K) (Nat.add ec27162_8072_1_1485 ec27162_8072_1_1534) (Bool.or Bool.true Bool.false) :=
  fun (H B K : Real) ↦ ec27162_8072_1_2815 H B K ec27162_8072_1_1485 ec27162_8072_1_1534 Bool.true Bool.false (ec27162_8072_1_2809 H B K ec27162_8072_1_1437 Bool.true (nat_lit 142208) (ec27162_8072_1_2811 H B K OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec27162_8072_1_276 (nat_lit 0) ec27162_8072_1_1373 (ec27162_8072_1_2817 H B K) (ec27162_8072_1_2806 H B K (nat_lit 1) ec27162_8072_1_276 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2186836)) (ec27162_8072_1_2989 H B K)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec27162_8072_1_2809 H B K ec27162_8072_1_1484 Bool.false (nat_lit 6399) (ec27162_8072_1_2814 H B K OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec27162_8072_1_416 (nat_lit 0) ec27162_8072_1_1427 (ec27162_8072_1_2817 H B K) (ec27162_8072_1_2806 H B K ec27162_8072_1_10 ec27162_8072_1_416 ec27162_8072_1_670 (ec27162_8072_1_2985 H B K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false)))

omit g in
theorem ec27162_8072_1_3129 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2804 H B K) (Nat.add ec27162_8072_1_2259 ec27162_8072_1_1644) Bool.false :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_3111 H B K (ec27162_8072_1_2950 A D κ H c B K g)

omit g in
theorem ec27162_8072_1_3132 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_1981 H B) (Nat.add ec27162_8072_1_863 ec27162_8072_1_1150) Bool.true :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec27162_8072_1_1981 H B) ec27162_8072_1_386 (ec27162_8072_1_178 B) ec27162_8072_1_863 ec27162_8072_1_1150 (ec27162_8072_1_2001 H B ec27162_8072_1_276 ec27162_8072_1_621 (nat_lit 5865) (ec27162_8072_1_1983 H B (nat_lit 1) ec27162_8072_1_276 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 26532)) (ec27162_8072_1_2779 H B))) (ec27162_8072_1_2012 H B (ec27162_8072_1_109 B) ec27162_8072_1_1092 (nat_lit 256) (ec27162_8072_1_1988 H B ec27162_8072_1_353 (ec27162_8072_1_109 B) (ec27162_8072_1_1513 H B) (ec27162_8072_1_1986 H B))) (ec27162_8072_1_3121 A D κ H c B K g)

omit g in
theorem ec27162_8072_1_3133 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_1978 H B) (Nat.add ec27162_8072_1_829 ec27162_8072_1_1148) Bool.true :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_1992 H B ec27162_8072_1_386 (ec27162_8072_1_178 B) ec27162_8072_1_829 ec27162_8072_1_1148 (ec27162_8072_1_2188 H B (nat_lit 5865) (ec27162_8072_1_2824 H B)) (ec27162_8072_1_2008 H B (ec27162_8072_1_109 B) ec27162_8072_1_1049 (nat_lit 256) (ec27162_8072_1_1987 H B ec27162_8072_1_360 (ec27162_8072_1_109 B) (ec27162_8072_1_1522 H B) (ec27162_8072_1_1985 H B))) (ec27162_8072_1_3121 A D κ H c B K g)

omit g in
theorem ec27162_8072_1_3136 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_1978 H B) (Nat.mul (Nat.succ (nat_lit 49)) ec27162_8072_1_1435) Bool.true :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_2010 H B ec27162_8072_1_1435 Bool.true (nat_lit 49) (ec27162_8072_1_3133 A D κ H c B K g)

omit g in
theorem ec27162_8072_1_3137 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_1981 H B) ec27162_8072_1_2094 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_1981 H B) (Nat.add ec27162_8072_1_1430 ec27162_8072_1_2094) (Bool.or Bool.true Bool.false) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_1996 H B ec27162_8072_1_1430 ec27162_8072_1_2094 Bool.true Bool.false (ec27162_8072_1_3132 A D κ H c B K g)

omit g in
theorem ec27162_8072_1_3138 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2804 H B K) (Nat.mul (Nat.succ (nat_lit 6399)) ec27162_8072_1_2503) Bool.false :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_2809 H B K ec27162_8072_1_2503 Bool.false (nat_lit 6399) (ec27162_8072_1_3129 A D κ H c B K g)

omit g in
theorem ec27162_8072_1_3139 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_1978 H B) ec27162_8072_1_2235 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_1978 H B) (Nat.add ec27162_8072_1_1499 ec27162_8072_1_2235) (Bool.or Bool.true Bool.true) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_2004 H B ec27162_8072_1_1499 ec27162_8072_1_2235 Bool.true Bool.true (ec27162_8072_1_3136 A D κ H c B K g)

omit g in
theorem ec27162_8072_1_3143 :
    ∀ (H B K : Real), @Eq.{1} Real (ec27162_8072_1_928 H K) (ec27162_8072_1_594 H K) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2804 H B K) (Nat.add ec27162_8072_1_1510 ec27162_8072_1_2213) Bool.false :=
  fun (H B K : Real) ↦ ec27162_8072_1_2812 H B K (ec27162_8072_1_928 H K) (ec27162_8072_1_594 H K) ec27162_8072_1_1510 ec27162_8072_1_2213 (ec27162_8072_1_2805 H B K ec27162_8072_1_308 (ec27162_8072_1_928 H K) ec27162_8072_1_1808 (ec27162_8072_1_2981 H B K)) (ec27162_8072_1_3051 H B K)

omit g in
theorem ec27162_8072_1_3144 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2804 H B K) (Nat.add ec27162_8072_1_1510 ec27162_8072_1_2213) Bool.false :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_3143 H B K (ec27162_8072_1_2277 A D κ H c B K g)

omit g in
theorem ec27162_8072_1_3148 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2804 H B K) ec27162_8072_1_2482 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2804 H B K) (Nat.add ec27162_8072_1_2513 ec27162_8072_1_2482) (Bool.or Bool.false Bool.false) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_2815 H B K ec27162_8072_1_2513 ec27162_8072_1_2482 Bool.false Bool.false (ec27162_8072_1_3138 A D κ H c B K g)

omit g in
theorem ec27162_8072_1_3154 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2804 H B K) (Nat.mul (Nat.succ (nat_lit 6399)) ec27162_8072_1_2466) Bool.false :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_2809 H B K ec27162_8072_1_2466 Bool.false (nat_lit 6399) (ec27162_8072_1_3144 A D κ H c B K g)

omit g in
theorem ec27162_8072_1_3155 :
    ∀ (H B K : Real), @LE.le.{0} Real Real.instLE (ec27162_8072_1_706 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_8072_1_928 H K) ec27162_8072_1_1216) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2804 H B K) (Nat.add ec27162_8072_1_1653 ec27162_8072_1_2161) Bool.false :=
  fun (H B K : Real) ↦ ec27162_8072_1_2813 H B K (ec27162_8072_1_706 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_8072_1_928 H K) ec27162_8072_1_1216) ec27162_8072_1_1653 ec27162_8072_1_2161 (ec27162_8072_1_2805 H B K ec27162_8072_1_806 (ec27162_8072_1_706 H B) (ec27162_8072_1_2393 H K) (ec27162_8072_1_2976 H B K)) (ec27162_8072_1_3085 H B K)

omit g in
theorem ec27162_8072_1_3175 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_1981 H B) (Nat.add ec27162_8072_1_1430 ec27162_8072_1_2094) (Bool.or Bool.true Bool.false) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_3137 A D κ H c B K g (ec27162_8072_1_1996 H B ec27162_8072_1_1103 ec27162_8072_1_1769 Bool.false Bool.false (ec27162_8072_1_1991 H B ec27162_8072_1_978 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec27162_8072_1_1981 H B) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec27162_8072_1_108 H) (nat_lit 0) ec27162_8072_1_828 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec27162_8072_1_1981 H B)) (ec27162_8072_1_1988 H B ec27162_8072_1_23 (ec27162_8072_1_108 H) ec27162_8072_1_643 (ec27162_8072_1_2737 H B)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec27162_8072_1_111 K) (ec27162_8072_1_108 H) (ec27162_8072_1_1729 A D κ H c B K g) (ec27162_8072_1_1046 A D κ H c B K g (ec27162_8072_1_1205 A D κ H c B K g))))) (ec27162_8072_1_1991 H B ec27162_8072_1_1693 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec27162_8072_1_1981 H B) (ec27162_8072_1_284 H B) (ec27162_8072_1_706 H B) ec27162_8072_1_1368 ec27162_8072_1_969 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec27162_8072_1_1981 H B) (ec27162_8072_1_109 B) (ec27162_8072_1_108 H) ec27162_8072_1_1055 ec27162_8072_1_893 (ec27162_8072_1_1983 H B ec27162_8072_1_353 (ec27162_8072_1_109 B) (ec27162_8072_1_1513 H B) (ec27162_8072_1_1986 H B)) (ec27162_8072_1_1983 H B ec27162_8072_1_23 (ec27162_8072_1_108 H) ec27162_8072_1_643 (ec27162_8072_1_2737 H B))) (ec27162_8072_1_1988 H B ec27162_8072_1_223 (ec27162_8072_1_706 H B) (ec27162_8072_1_1111 H) (ec27162_8072_1_2609 H B)) (ec27162_8072_1_2950 A D κ H c B K g))))

omit g in
theorem ec27162_8072_1_3182 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LT.lt.{0} Real Real.instLT ec27162_8072_1_386 (ec27162_8072_1_882 H B) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 26532) ec27162_8072_1_510 (ec27162_8072_1_1741 H B) (Nat.add ec27162_8072_1_1430 ec27162_8072_1_2094) ec27162_8072_1_386 (ec27162_8072_1_882 H B) (Nat.mul (nat_lit 5865) ec27162_8072_1_628) (Nat.mul (nat_lit 256) ec27162_8072_1_965) (ec27162_8072_1_2012 H B ec27162_8072_1_276 ec27162_8072_1_628 (nat_lit 5865) (ec27162_8072_1_1988 H B (nat_lit 1) ec27162_8072_1_276 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 26532)) (ec27162_8072_1_2779 H B))) (ec27162_8072_1_2001 H B (ec27162_8072_1_706 H B) ec27162_8072_1_965 (nat_lit 256) (ec27162_8072_1_1983 H B ec27162_8072_1_223 (ec27162_8072_1_706 H B) (ec27162_8072_1_1111 H) (ec27162_8072_1_2609 H B))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec27162_8072_1_3175 A D κ H c B K g)

omit g in
theorem ec27162_8072_1_3192 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_1799 H B) (Nat.add ec27162_8072_1_879 ec27162_8072_1_956) Bool.true :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_1822 H B ec27162_8072_1_386 (ec27162_8072_1_882 H B) ec27162_8072_1_879 ec27162_8072_1_956 (ec27162_8072_1_1830 H B ec27162_8072_1_276 ec27162_8072_1_603 (nat_lit 5865) (ec27162_8072_1_1803 H B ec27162_8072_1_30 ec27162_8072_1_276 (ec27162_8072_1_935 H B) (ec27162_8072_1_2554 H B))) (ec27162_8072_1_1825 H B (ec27162_8072_1_706 H B) ec27162_8072_1_816 (nat_lit 256) (ec27162_8072_1_1797 H B ec27162_8072_1_188 (ec27162_8072_1_706 H B) (ec27162_8072_1_1261 H B) (ec27162_8072_1_1792 H B))) (ec27162_8072_1_3182 A D κ H c B K g)

omit g in
theorem ec27162_8072_1_3194 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_1799 H B) (Nat.mul (Nat.succ (nat_lit 65535)) ec27162_8072_1_1317) Bool.true :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_1827 H B ec27162_8072_1_1317 Bool.true (nat_lit 65535) (ec27162_8072_1_3192 A D κ H c B K g)

omit g in
theorem ec27162_8072_1_3195 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_1799 H B) ec27162_8072_1_1637 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_1799 H B) (Nat.add ec27162_8072_1_1406 ec27162_8072_1_1637) (Bool.or Bool.true Bool.true) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec27162_8072_1_1799 H B) ec27162_8072_1_1406 ec27162_8072_1_1637 Bool.true Bool.true (ec27162_8072_1_3194 A D κ H c B K g)

omit g in
theorem ec27162_8072_1_3214 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_1799 H B) (Nat.add ec27162_8072_1_1406 ec27162_8072_1_1637) (Bool.or Bool.true Bool.true) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_3195 A D κ H c B K g (ec27162_8072_1_1827 H B ec27162_8072_1_1579 Bool.true (nat_lit 255) (ec27162_8072_1_1822 H B (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec27162_8072_1_706 H B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_8072_1_551 H B) ec27162_8072_1_376) ec27162_8072_1_991 ec27162_8072_1_1220 (ec27162_8072_1_1830 H B (ec27162_8072_1_706 H B) ec27162_8072_1_890 (nat_lit 65536) (ec27162_8072_1_1803 H B ec27162_8072_1_188 (ec27162_8072_1_706 H B) (ec27162_8072_1_1261 H B) (ec27162_8072_1_1792 H B))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec27162_8072_1_1799 H B) (ec27162_8072_1_551 H B) ec27162_8072_1_376 ec27162_8072_1_504 ec27162_8072_1_912 (ec27162_8072_1_1797 H B (nat_lit 1) (ec27162_8072_1_551 H B) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1604584448)) (ec27162_8072_1_2680 H B)) (ec27162_8072_1_2102 H B (nat_lit 1048576) (ec27162_8072_1_2679 H B))) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec27162_8072_1_551 H B)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec27162_8072_1_551 H B) (ec27162_8072_1_2949 A D κ H c B K g)))))

omit g in
theorem ec27162_8072_1_3215 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2804 H B K) (Nat.add ec27162_8072_1_2603 ec27162_8072_1_2660) (Bool.or Bool.false Bool.false) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_3002 H B K (ec27162_8072_1_3116 A D κ H c B K g)

omit g in
theorem ec27162_8072_1_3217 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LT.lt.{0} Real Real.instLT ec27162_8072_1_402 (ec27162_8072_1_551 H B) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 1604584448) ec27162_8072_1_301 (ec27162_8072_1_1643 H B) (Nat.add ec27162_8072_1_1406 ec27162_8072_1_1637) ec27162_8072_1_402 (ec27162_8072_1_551 H B) (Nat.mul (nat_lit 452864) ec27162_8072_1_650) (ec27162_8072_1_371 (nat_lit 1)) (ec27162_8072_1_2102 H B (nat_lit 452864) (ec27162_8072_1_2679 H B)) (ec27162_8072_1_1803 H B (nat_lit 1) (ec27162_8072_1_551 H B) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1604584448)) (ec27162_8072_1_2680 H B)) (nat_lit 255) (@Eq.refl.{1} Bool Bool.true) (ec27162_8072_1_3214 A D κ H c B K g)

omit g in
theorem ec27162_8072_1_3219 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LE.le.{0} Real Real.instLE (ec27162_8072_1_551 H B) (ec27162_8072_1_785 H B) → @LT.lt.{0} Real Real.instLT ec27162_8072_1_402 (ec27162_8072_1_785 H B) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_464 (ec27162_8072_1_551 H B) (ec27162_8072_1_785 H B) (ec27162_8072_1_3217 A D κ H c B K g)

omit g in
theorem ec27162_8072_1_3220 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LT.lt.{0} Real Real.instLT ec27162_8072_1_402 (ec27162_8072_1_785 H B) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_3219 A D κ H c B K g (ec27162_8072_1_1412 H B)

omit g in
theorem ec27162_8072_1_3227 :
    ∀ (H B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2804 H B K) (Nat.add ec27162_8072_1_2343 ec27162_8072_1_2170) (Bool.or Bool.false Bool.true) :=
  fun (H B K : Real) ↦ ec27162_8072_1_3008 H B K (ec27162_8072_1_3120 H B K)

omit g in
theorem ec27162_8072_1_3228 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2804 H B K) ec27162_8072_1_2840 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2804 H B K) (Nat.add ec27162_8072_1_2792 ec27162_8072_1_2840) (Bool.or Bool.false Bool.false) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_2815 H B K ec27162_8072_1_2792 ec27162_8072_1_2840 Bool.false Bool.false (ec27162_8072_1_3215 A D κ H c B K g)

omit g in
theorem ec27162_8072_1_3238 :
    ∀ (H B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2804 H B K) ec27162_8072_1_2789 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2804 H B K) (Nat.add ec27162_8072_1_2631 ec27162_8072_1_2789) (Bool.or Bool.true Bool.true) :=
  fun (H B K : Real) ↦ ec27162_8072_1_2815 H B K ec27162_8072_1_2631 ec27162_8072_1_2789 Bool.true Bool.true (ec27162_8072_1_3227 H B K)

omit g in
theorem ec27162_8072_1_3251 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2804 H B K) (Nat.add ec27162_8072_1_2332 ec27162_8072_1_2483) (Bool.or Bool.false Bool.false) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_3035 A D κ H c B K g (ec27162_8072_1_3154 A D κ H c B K g)

omit g in
theorem ec27162_8072_1_3253 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2804 H B K) ec27162_8072_1_2720 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2804 H B K) (Nat.add ec27162_8072_1_2681 ec27162_8072_1_2720) (Bool.or Bool.false Bool.false) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_2815 H B K ec27162_8072_1_2681 ec27162_8072_1_2720 Bool.false Bool.false (ec27162_8072_1_3251 A D κ H c B K g)

omit g in
@[reducible] noncomputable def ec27162_8072_1_3695 :
    Real → Real → Real → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (H B K : Real) (θ : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 562949953421314000000003600) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ)

omit g in
@[reducible] noncomputable def ec27162_8072_1_3716 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (H K : Real) ↦ ec27162_8072_1_3481 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_3730 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (H K : Real) ↦ ec27162_8072_1_3503 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_3757 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (H K : Real) ↦ ec27162_8072_1_3523 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_3764 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (H K : Real) ↦ ec27162_8072_1_3508 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_3812 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (H K : Real) ↦ ec27162_8072_1_3502 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_3815 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (H K : Real) ↦ ec27162_8072_1_3572 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_3819 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (H B : Real) ↦ ec27162_8072_1_3488 H B

omit g in
@[reducible] noncomputable def ec27162_8072_1_3827 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (H B : Real) ↦ ec27162_8072_1_3596 H B

omit g in
@[reducible] noncomputable def ec27162_8072_1_3837 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (H K : Real) ↦ ec27162_8072_1_3499 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_3866 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (H K : Real) ↦ ec27162_8072_1_3540 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_3869 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (H K : Real) ↦ ec27162_8072_1_3601 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_3875 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (H K : Real) ↦ ec27162_8072_1_3552 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_3897 :
    Real → Real → Real → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_3695 H B K θ

omit g in
@[reducible] noncomputable def ec27162_8072_1_3970 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (H K : Real) ↦ ec27162_8072_1_3716 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_3979 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (H K : Real) ↦ ec27162_8072_1_3757 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_3986 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (H K : Real) ↦ ec27162_8072_1_3764 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_3988 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (H K : Real) ↦ ec27162_8072_1_3812 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_3992 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (H K : Real) ↦ ec27162_8072_1_3869 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_4002 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (H K : Real) ↦ ec27162_8072_1_3875 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_4005 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (H B : Real) ↦ ec27162_8072_1_3819 H B

omit g in
@[reducible] noncomputable def ec27162_8072_1_4024 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (H K : Real) ↦ ec27162_8072_1_3815 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_4026 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (H K : Real) ↦ ec27162_8072_1_3837 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_4072 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (H K : Real) ↦ ec27162_8072_1_3866 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_4091 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (H B : Real) ↦ ec27162_8072_1_3827 H B

omit g in
@[reducible] noncomputable def ec27162_8072_1_4096 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (H K : Real) ↦ ec27162_8072_1_3730 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_4156 :
    Real → Real → Real → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_3897 H B K θ

omit g in
@[reducible] noncomputable def ec27162_8072_1_4254 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (B T : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 484) ec27162_8072_1_547 (ec27162_8072_1_4246 B T)

omit g in
@[reducible] noncomputable def ec27162_8072_1_4274 :
    Real → Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (H c B T : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4255844) ec27162_8072_1_1520 (ec27162_8072_1_4269 H c B T)

/-! ## Lift -/

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation
end
end


