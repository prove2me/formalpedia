-- Prove2me | Definitions.hex_a4.hex_15.Def_OAIQ844VE359
-- name    : OAIQ844VE359
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T21:02:57.931668+00:00
-- url     : https://prove2.me/theorems/a415e47b-30d7-5df4-8aea-d407f574e52f
-- title:
--   Definitions bundle OAIQ844VE359 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 148 declarations of OpenAI's Lean: 143 definitions and 5 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1649`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1674`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1697`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_4297`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_4298`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_4300`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_4304`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_4372`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_4394`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_4422`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_4431`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_4433`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_4461`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_4471`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_4474`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_4477`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_4488`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_4490`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_4508`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_4510`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_4511`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_4520`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_4523`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_4528`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_4529`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_4534`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_4542`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_4546`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_4547`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_4556`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_4557`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_4560`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_4562`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_4564`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_4565`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_4566`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_4569`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_4571`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_4573`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_4577` and 103 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_ChartBound`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ChartBound.lean), [`EffectiveVojta_Jacobian_ShortRows`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ShortRows.lean), [`EffectiveVojta_Obstruction_FullProbeCertificate`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/FullProbeCertificate.lean), [`EffectiveVojta_Obstruction_ProbeBounds`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/ProbeBounds.lean), [`EffectiveVojta_Obstruction_ProbeDimensions`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/ProbeDimensions.lean), [`EffectiveVojta_Obstruction_TransportParameters`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TransportParameters.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE346`, `OAIQ844VE347`, `OAIQ844VE348`, `OAIQ844VE349`, `OAIQ844VE350` and `OAIQ844VE351` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE368`, `OAIQ844VE369`, `OAIQ844VE370`, `OAIQ844VE371` and `OAIQ844VE372`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Pointwise.Set.ListOfFn
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Algebra.Polynomial.Taylor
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
import Mathlib.Analysis.Normed.Ring.Basic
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
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.PrimeFin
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
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Gershgorin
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
import Mathlib.RingTheory.Congruence.Defs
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
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.ProxyType
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_ef.hex_ea.Def_OAIQ844VE346
import Definitions.hex_a7.hex_ea.Def_OAIQ844VE347
import Definitions.hex_09.hex_b4.Def_OAIQ844VE348
import Definitions.hex_0f.hex_0a.Def_OAIQ844VE349
import Definitions.hex_7a.hex_60.Def_OAIQ844VE350
import Definitions.hex_b6.hex_b1.Def_OAIQ844VE351

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_ChartBound
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instIsOrderedModuleR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instLattice _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderZ _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveId _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveToRingHom _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Vojta.Geometry.UltrametricSeminorm.instSystemSpot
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
theorem ec97860_2686_1_2719 :
    ∀ (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) c → @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c))) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c)) :=
  fun (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (hc : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) c) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c)))) ↦ ec97860_2686_1_1165 n c H I A ec_h0 ec_h2 C hc h

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2733 :
    ∀ (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.EffectiveVojta.Jacobian.NoSeed → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) c → @LE.le.{0} Real Real.instLE (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c)) H → @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c))) → @Eq.{1} Nat (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.m I A C) (@Nat.ceil.{0} Real Real.semiring Real.partialOrder (@FloorRing.toFloorSemiring.{0} Real Real.instRing Real.linearOrder Real.instFloorRing) (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 6) (instOfNatNat (nat_lit 6))) n)) → ∀ (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Target I A ec_h0 ec_h1 ec_h2 C H u → (∀ (p : @MvPolynomial.{0, 0} I Int Int.instCommSemiring), @Ne.{1} (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) p (@OfNat.ofNat.{0} (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) (nat_lit 0) (@Zero.toOfNat0.{0} (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) (@MulZeroClass.toZero.{0} (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) (@instMulZeroClassOfSemiring.{0} (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) (@AddMonoidAlgebra.semiring.{0, 0} Int (@Finsupp.{0, 0} I Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} Int Int.instCommSemiring) (@Finsupp.instAddMonoid.{0, 0} I Nat Nat.instAddMonoid)))))) → @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast (@MvPolynomial.totalDegree.{0, 0} Int I Int.instCommSemiring p)) (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) n) → (∀ (i : @Finsupp.{0, 0} I Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)), @LE.le.{0} Real Real.instLE (@abs.{0} Real Real.lattice Real.instAddGroup (@Int.cast.{0} Real Real.instIntCast (@MvPolynomial.coeff.{0, 0} Int I Int.instCommSemiring i p))) (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H c))) → @Ne.{1} Int (@DFunLike.coe.{1, 1, 1} (@RingHom.{0, 0} (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) Int (@AddMonoidAlgebra.nonAssocSemiring.{0, 0} Int (@Finsupp.{0, 0} I Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} Int Int.instCommSemiring) (@Finsupp.instAddZeroClass.{0, 0} I Nat (@AddMonoid.toAddZeroClass.{0} Nat Nat.instAddMonoid))) (@Semiring.toNonAssocSemiring.{0} Int (@CommSemiring.toSemiring.{0} Int Int.instCommSemiring))) (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) (fun (x : @MvPolynomial.{0, 0} I Int Int.instCommSemiring) ↦ Int) (@RingHom.instFunLike.{0, 0} (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) Int (@AddMonoidAlgebra.nonAssocSemiring.{0, 0} Int (@Finsupp.{0, 0} I Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} Int Int.instCommSemiring) (@Finsupp.instAddZeroClass.{0, 0} I Nat (@AddMonoid.toAddZeroClass.{0} Nat Nat.instAddMonoid))) (@Semiring.toNonAssocSemiring.{0} Int (@CommSemiring.toSemiring.{0} Int Int.instCommSemiring))) (@MvPolynomial.eval.{0, 0} Int I Int.instCommSemiring (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData.x I A u)) p) (@OfNat.ofNat.{0} Int (nat_lit 0) (@instOfNat (nat_lit 0)))) → ∀ (chart : @OAI.NumberTheory.Transcendence.Arith.Place.{0} Rat Rat.instField → A), (∀ (v : @NumberField.InfinitePlace.{0} Rat Rat.instField), @Eq.{1} A (chart (@OAI.NumberTheory.Transcendence.Arith.Place.inf.{0} Rat Rat.instField v)) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.star I A C)) → Not (@LE.le.{0} Real Real.instLE (ec97860_2686_1_670 I A ec_h0 ec_h1 C u chart) (ec97860_2686_1_451 n H)) → False :=
  fun (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (no : OAI.NumberTheory.EffectiveVojta.Jacobian.NoSeed) (hc : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) c) (hH : @LE.le.{0} Real Real.instLE (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c)) H) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c)))) (hm : @Eq.{1} Nat (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.m I A C) (@Nat.ceil.{0} Real Real.semiring Real.partialOrder (@FloorRing.toFloorSemiring.{0} Real Real.instRing Real.linearOrder Real.instFloorRing) (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 6) (instOfNatNat (nat_lit 6))) n))) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (t : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Target I A ec_h0 ec_h1 ec_h2 C H u) (avoid : ∀ (p : @MvPolynomial.{0, 0} I Int Int.instCommSemiring), @Ne.{1} (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) p (@OfNat.ofNat.{0} (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) (nat_lit 0) (@Zero.toOfNat0.{0} (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) (@MulZeroClass.toZero.{0} (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) (@instMulZeroClassOfSemiring.{0} (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) (@AddMonoidAlgebra.semiring.{0, 0} Int (@Finsupp.{0, 0} I Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} Int Int.instCommSemiring) (@Finsupp.instAddMonoid.{0, 0} I Nat Nat.instAddMonoid)))))) → @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast (@MvPolynomial.totalDegree.{0, 0} Int I Int.instCommSemiring p)) (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) n) → (∀ (i : @Finsupp.{0, 0} I Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)), @LE.le.{0} Real Real.instLE (@abs.{0} Real Real.lattice Real.instAddGroup (@Int.cast.{0} Real Real.instIntCast (@MvPolynomial.coeff.{0, 0} Int I Int.instCommSemiring i p))) (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H c))) → @Ne.{1} Int (@DFunLike.coe.{1, 1, 1} (@RingHom.{0, 0} (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) Int (@AddMonoidAlgebra.nonAssocSemiring.{0, 0} Int (@Finsupp.{0, 0} I Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} Int Int.instCommSemiring) (@Finsupp.instAddZeroClass.{0, 0} I Nat (@AddMonoid.toAddZeroClass.{0} Nat Nat.instAddMonoid))) (@Semiring.toNonAssocSemiring.{0} Int (@CommSemiring.toSemiring.{0} Int Int.instCommSemiring))) (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) (fun (x : @MvPolynomial.{0, 0} I Int Int.instCommSemiring) ↦ Int) (@RingHom.instFunLike.{0, 0} (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) Int (@AddMonoidAlgebra.nonAssocSemiring.{0, 0} Int (@Finsupp.{0, 0} I Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} Int Int.instCommSemiring) (@Finsupp.instAddZeroClass.{0, 0} I Nat (@AddMonoid.toAddZeroClass.{0} Nat Nat.instAddMonoid))) (@Semiring.toNonAssocSemiring.{0} Int (@CommSemiring.toSemiring.{0} Int Int.instCommSemiring))) (@MvPolynomial.eval.{0, 0} Int I Int.instCommSemiring (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData.x I A u)) p) (@OfNat.ofNat.{0} Int (nat_lit 0) (@instOfNat (nat_lit 0)))) (chart : @OAI.NumberTheory.Transcendence.Arith.Place.{0} Rat Rat.instField → A) (hs : ∀ (v : @NumberField.InfinitePlace.{0} Rat Rat.instField), @Eq.{1} A (chart (@OAI.NumberTheory.Transcendence.Arith.Place.inf.{0} Rat Rat.instField v)) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.star I A C)) (h_1 : Not (@LE.le.{0} Real Real.instLE (ec97860_2686_1_670 I A ec_h0 ec_h1 C u chart) (ec97860_2686_1_451 n H))) ↦ ec97860_2686_1_2492 n c H I A ec_h0 ec_h2 C no hc hH h hm (@Nonempty.intro.{2} (OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData (ec97860_2686_1_842 I A C) (ec97860_2686_1_1047 I A C) (ec97860_2686_1_1261 n c) H c) (ec97860_2686_1_2702 n c H I A ec_h0 ec_h1 ec_h2 C h hm u t avoid (ec97860_2686_1_2379 n c H I A ec_h0 ec_h1 ec_h2 C h u (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.degreeBounds_of_gain I A ec_h0 ec_h1 ec_h2 C n H u (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.mono (ec97860_2686_1_2705 n c H) H n I ec_h0 A ec_h2 C h (@div_le_self.{0} Real ec97860_2686_1_52 Real.partialOrder ec97860_2686_1_852 H (ec97860_2686_1_2704 n c) Real.instIsStrictOrderedRing (@ec97860_2686_1_2 (ec97860_2686_1_9 (@Zero.toOfNat0.{0} Real ec97860_2686_1_496)) ec97860_2686_1_160 H (@zero_le_one.{0} Real ec97860_2686_1_496 Real.instOne ec97860_2686_1_34 Real.instZeroLEOneClass) (@ec97860_2686_1_2 ec97860_2686_1_160 (ec97860_2686_1_2704 n c) H (ec97860_2686_1_2719 n c H I A ec_h0 ec_h2 C hc h) hH)) (ec97860_2686_1_2719 n c H I A ec_h0 ec_h2 C hc h))) t chart hs (@Eq.mp.{0} (Not (@LE.le.{0} Real Real.instLE (ec97860_2686_1_2718 I A ec_h0 ec_h1 C u chart) (ec97860_2686_1_2703 n H))) (@LT.lt.{0} Real (@Preorder.toLT.{0} Real (@PartialOrder.toPreorder.{0} Real (@LinearOrder.toPartialOrder.{0} Real Real.linearOrder))) (ec97860_2686_1_2703 n H) (ec97860_2686_1_2718 I A ec_h0 ec_h1 C u chart)) (@propext (Not (@LE.le.{0} Real (@Preorder.toLE.{0} Real (ec97860_2686_1_2720 Real Real.linearOrder)) (ec97860_2686_1_2718 I A ec_h0 ec_h1 C u chart) (ec97860_2686_1_2703 n H))) (@LT.lt.{0} Real (@Preorder.toLT.{0} Real (ec97860_2686_1_2720 Real Real.linearOrder)) (ec97860_2686_1_2703 n H) (ec97860_2686_1_2718 I A ec_h0 ec_h1 C u chart)) (@not_le.{0} Real Real.linearOrder (ec97860_2686_1_2718 I A ec_h0 ec_h1 C u chart) (ec97860_2686_1_2703 n H))) h_1)) (@Eq.mpr.{0} (@Filter.Eventually.{0} Nat (fun (p : Nat) ↦ ∀ [inst : Fact (Nat.Prime p)], @OAI.NumberTheory.Vojta.Geometry.Jacobian.HasChartPoly I ec_h0 ec_h1 A (ec97860_2686_1_2709 I A C) (ec97860_2686_1_2708 I A C) (ec97860_2686_1_1051 n) (ec97860_2686_1_2721 I A C) (ec97860_2686_1_179 (ec97860_2686_1_2714 I A C) (ec97860_2686_1_560 p (ec97860_2686_1_2721 I A C))) p inst) ec97860_2686_1_27) (@Filter.Eventually.{0} Nat (fun (p : Nat) ↦ ∀ [inst : Fact (Nat.Prime p)], @OAI.NumberTheory.Vojta.Geometry.Jacobian.HasChartPoly I ec_h0 ec_h1 A (ec97860_2686_1_2709 I A C) (ec97860_2686_1_2708 I A C) (ec97860_2686_1_1051 n) (ec97860_2686_1_2722 I A C) (ec97860_2686_1_179 (ec97860_2686_1_2712 I A C) (ec97860_2686_1_560 p (ec97860_2686_1_2722 I A C))) p inst) ec97860_2686_1_27) (@id.{0} (@Eq.{1} Prop (@Filter.Eventually.{0} Nat (fun (p : Nat) ↦ ∀ [inst : Fact (Nat.Prime p)], @OAI.NumberTheory.Vojta.Geometry.Jacobian.HasChartPoly I ec_h0 ec_h1 A (ec97860_2686_1_2709 I A C) (ec97860_2686_1_2708 I A C) (ec97860_2686_1_1051 n) (ec97860_2686_1_2721 I A C) (ec97860_2686_1_179 (ec97860_2686_1_2714 I A C) (ec97860_2686_1_560 p (ec97860_2686_1_2721 I A C))) p inst) ec97860_2686_1_27) (@Filter.Eventually.{0} Nat (fun (p : Nat) ↦ ∀ [inst : Fact (Nat.Prime p)], @OAI.NumberTheory.Vojta.Geometry.Jacobian.HasChartPoly I ec_h0 ec_h1 A (ec97860_2686_1_2709 I A C) (ec97860_2686_1_2708 I A C) (ec97860_2686_1_1051 n) (ec97860_2686_1_2722 I A C) (ec97860_2686_1_179 (ec97860_2686_1_2712 I A C) (ec97860_2686_1_560 p (ec97860_2686_1_2722 I A C))) p inst) ec97860_2686_1_27)) (@ec97860_2686_1_66 (ec97860_2686_1_2714 I A C) (ec97860_2686_1_2712 I A C) (fun (_a : Nat) ↦ @Filter.Eventually.{0} Nat (fun (p : Nat) ↦ ∀ [inst : Fact (Nat.Prime p)], @OAI.NumberTheory.Vojta.Geometry.Jacobian.HasChartPoly I ec_h0 ec_h1 A (ec97860_2686_1_2709 I A C) (ec97860_2686_1_2708 I A C) (ec97860_2686_1_1051 n) (ec97860_2686_1_2724 I A C) (ec97860_2686_1_179 _a (ec97860_2686_1_560 p (ec97860_2686_1_2724 I A C))) p inst) ec97860_2686_1_27) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.scale I ec_h0 A ec_h2 C n (ec97860_2686_1_2705 n c H) h))) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.exists_chart_polynomial n (ec97860_2686_1_2711 I A C) I ec_h0 ec_h1 A ec_h2 (ec97860_2686_1_1096 n c H I A ec_h0 ec_h2 C h) (ec97860_2686_1_1089 n c H I A ec_h0 ec_h2 C h) (ec97860_2686_1_1094 n c H I A ec_h0 ec_h2 C h) (ec97860_2686_1_2709 I A C) (ec97860_2686_1_2708 I A C) (ec97860_2686_1_1568 n c H I A ec_h0 ec_h2 C h) (ec97860_2686_1_1605 n c H I A ec_h0 ec_h2 C h) (fun (eq : @Eq.{1} (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) (ec97860_2686_1_2709 I A C) (ec97860_2686_1_1118 I)) ↦ ec97860_2686_1_1821 H I A ec_h0 ec_h1 ec_h2 C u t (@Eq.mpr.{0} (@Eq.{1} Int (ec97860_2686_1_2727 I A C u) ec97860_2686_1_106) (@Eq.{1} Int (ec97860_2686_1_2726 I A C u) ec97860_2686_1_106) (@id.{0} (@Eq.{1} Prop (@Eq.{1} Int (ec97860_2686_1_2727 I A C u) ec97860_2686_1_106) (@Eq.{1} Int (ec97860_2686_1_2726 I A C u) ec97860_2686_1_106)) (@ec97860_2686_1_71 (ec97860_2686_1_2727 I A C u) (ec97860_2686_1_2726 I A C u) (fun (_a : Int) ↦ @Eq.{1} Int _a ec97860_2686_1_106) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.z.eq_1 I A C (ec97860_2686_1_2706 I A u)))) (@Eq.mpr.{0} (@Eq.{1} Int (ec97860_2686_1_2726 I A C u) ec97860_2686_1_106) (@Eq.{1} Int (ec97860_2686_1_2725 I A u) ec97860_2686_1_106) (@id.{0} (@Eq.{1} Prop (@Eq.{1} Int (ec97860_2686_1_2726 I A C u) ec97860_2686_1_106) (@Eq.{1} Int (ec97860_2686_1_2725 I A u) ec97860_2686_1_106)) (@congrArg.{1, 1} (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) Prop (ec97860_2686_1_2709 I A C) (ec97860_2686_1_1118 I) (fun (_a : @MvPolynomial.{0, 0} I Int Int.instCommSemiring) ↦ @Eq.{1} Int (ec97860_2686_1_2713 I A u _a) ec97860_2686_1_106) eq)) (@Eq.mpr.{0} (@Eq.{1} Int (ec97860_2686_1_2725 I A u) ec97860_2686_1_106) (@Eq.{1} Int ec97860_2686_1_415 ec97860_2686_1_106) (@id.{0} (@Eq.{1} Prop (@Eq.{1} Int (ec97860_2686_1_2725 I A u) ec97860_2686_1_106) (@Eq.{1} Int ec97860_2686_1_415 ec97860_2686_1_106)) (@ec97860_2686_1_71 (ec97860_2686_1_2725 I A u) ec97860_2686_1_415 (fun (_a : Int) ↦ @Eq.{1} Int _a ec97860_2686_1_106) (ec97860_2686_1_1078 I (ec97860_2686_1_857 I) ec97860_2686_1_126 (ec97860_2686_1_938 I) (ec97860_2686_1_1897 I) (ec97860_2686_1_2707 I A u)))) ec97860_2686_1_553)))) (fun (a : A) (eq : @Eq.{1} (@MvPolynomial.{0, 0} I Int ec97860_2686_1_75) (ec97860_2686_1_2717 I A ec_h0 ec_h1 C (ec97860_2686_1_2708 I A C a)) (ec97860_2686_1_1262 I)) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Target.jac_ne I A ec_h0 ec_h1 ec_h2 C H u t a (@Eq.mpr.{0} (@Eq.{1} Int (ec97860_2686_1_2731 I A ec_h0 ec_h1 C u a) ec97860_2686_1_106) (@Eq.{1} Int (ec97860_2686_1_2732 I A ec_h0 ec_h1 C u a) ec97860_2686_1_106) (@id.{0} (@Eq.{1} Prop (@Eq.{1} Int (ec97860_2686_1_2731 I A ec_h0 ec_h1 C u a) ec97860_2686_1_106) (@Eq.{1} Int (ec97860_2686_1_2732 I A ec_h0 ec_h1 C u a) ec97860_2686_1_106)) (@ec97860_2686_1_71 (ec97860_2686_1_2731 I A ec_h0 ec_h1 C u a) (ec97860_2686_1_2732 I A ec_h0 ec_h1 C u a) (fun (_a : Int) ↦ @Eq.{1} Int _a ec97860_2686_1_106) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.jac.eq_1 I A C ec_h0 ec_h1 (ec97860_2686_1_2728 I A u) a))) (@Eq.mpr.{0} (@Eq.{1} Int (ec97860_2686_1_2732 I A ec_h0 ec_h1 C u a) ec97860_2686_1_106) (@Eq.{1} Int (ec97860_2686_1_2729 I A u (ec97860_2686_1_1262 I)) ec97860_2686_1_106) (@id.{0} (@Eq.{1} Prop (@Eq.{1} Int (ec97860_2686_1_2732 I A ec_h0 ec_h1 C u a) ec97860_2686_1_106) (@Eq.{1} Int (ec97860_2686_1_2729 I A u (ec97860_2686_1_1262 I)) ec97860_2686_1_106)) (@congrArg.{1, 1} (@MvPolynomial.{0, 0} I Int ec97860_2686_1_75) Prop (ec97860_2686_1_2730 I A ec_h0 ec_h1 C a) (ec97860_2686_1_1262 I) (fun (_a : @MvPolynomial.{0, 0} I Int ec97860_2686_1_75) ↦ @Eq.{1} Int (ec97860_2686_1_2729 I A u _a) ec97860_2686_1_106) eq)) (@Eq.mpr.{0} (@Eq.{1} Int (ec97860_2686_1_2729 I A u (ec97860_2686_1_1262 I)) ec97860_2686_1_106) (@Eq.{1} Int ec97860_2686_1_415 ec97860_2686_1_106) (@id.{0} (@Eq.{1} Prop (@Eq.{1} Int (ec97860_2686_1_2729 I A u (ec97860_2686_1_1262 I)) ec97860_2686_1_106) (@Eq.{1} Int ec97860_2686_1_415 ec97860_2686_1_106)) (@ec97860_2686_1_71 (ec97860_2686_1_2729 I A u (ec97860_2686_1_167 I (ec97860_2686_1_135 I (ec97860_2686_1_1025 I)))) ec97860_2686_1_415 (fun (_a : Int) ↦ @Eq.{1} Int _a ec97860_2686_1_106) (ec97860_2686_1_1078 I (ec97860_2686_1_1025 I) ec97860_2686_1_126 (ec97860_2686_1_938 I) (ec97860_2686_1_1897 I) (ec97860_2686_1_2707 I A u)))) ec97860_2686_1_553)))) (@Eq.mpr.{0} (@LE.le.{0} Real Real.instLE (ec97860_2686_1_357 n) (ec97860_2686_1_204 I A C)) (@LE.le.{0} Real Real.instLE (ec97860_2686_1_357 n) (ec97860_2686_1_792 n)) (@id.{0} (@Eq.{1} Prop (@LE.le.{0} Real Real.instLE (ec97860_2686_1_357 n) (ec97860_2686_1_204 I A C)) (@LE.le.{0} Real Real.instLE (ec97860_2686_1_357 n) (ec97860_2686_1_792 n))) (ec97860_2686_1_858 n I A C (fun (_a : Nat) ↦ @LE.le.{0} Real Real.instLE (ec97860_2686_1_357 n) (ec97860_2686_1_30 _a)) hm)) (@Nat.le_ceil.{0} Real Real.semiring Real.linearOrder ec97860_2686_1_122 (ec97860_2686_1_357 n))))))))

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
theorem estimate (no : NoSeed) (hc : 1 ≤ c) (hH : (@Nat.iterate Real Real.exp (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) n c)) ≤ H)
    (h : C.Bounds n (H / (@Nat.iterate Real Real.exp (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) n c)))) (hm : C.m = ⌈exp^[6] n⌉₊)
    {u : LabelData I A} (t : C.Target H u)
    (avoid : ∀ p : MvPolynomial I ℤ, p ≠ 0 → p.totalDegree ≤ exp^[100] n →
      (∀ i, |((p.coeff i : ℤ) : ℝ)| ≤ exp (H / c)) → eval u.x p ≠ 0)
    {chart : Place ℚ → A} (hs : ∀ v, chart (.inf v) = C.star) :
    C.score u.x u.y chart ≤ H / n := by
  exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Decidable.byContradiction (@LE.le Real Real.instLE (ec97860_2686_1_670 I A ec_h0 ec_h1 C u chart) (ec97860_2686_1_451 n H)) (Real.decidableLE (ec97860_2686_1_670 I A ec_h0 ec_h1 C u chart) (ec97860_2686_1_451 n H)) (ec97860_2686_1_2733 n c H I A ec_h0 ec_h1 ec_h2 C no hc hH h hm u t avoid chart hs)))

end

/-- The integer Jacobian estimate assuming there are no seeds. -/
theorem bound_of_noSeed (no : NoSeed) : IntegerJacobianBound := by
  intro I A _ _ _ _ _ n c H hn hc hH hi ha Z N dz dn sz sn x y sx sy _ hz hj hv av chart
  obtain ⟨v₀⟩ := (inferInstance : Nonempty (NumberField.InfinitePlace ℚ))
  let m := ⌈exp^[6] n⌉₊
  let C : Frame I A := ⟨Z, N, chart (.inf v₀), m, m ^ 3⟩
  have b := threshold_one hn hc
  have h : C.Bounds n (H / exp^[100] (n + c)) :=
    ⟨hn, hi, ha, (long hn).trans (Nat.le_ceil _), rfl,
      (one_le_div (zero_lt_one.trans_le b)).mpr hH,
      ⟨dz, fun i => Short.iff_abs.mpr (sz i)⟩,
      fun a i => ⟨dn a i, fun j => Short.iff_abs.mpr (sn a i j)⟩⟩
  have full : C.Bounds n H := h.mono (div_le_self (zero_le_one.trans (b.trans hH)) b)
  obtain ⟨u, hu, hx, hy⟩ := Frame.exists_target full x y (fun i => Short.iff_abs.mpr (sx i))
    (fun a i => Short.iff_abs.mpr (sy a i)) hz hj hv
  change C.score x y chart ≤ H / n
  rw [← hx, ← hy]
  apply estimate no hc hH h rfl hu
  · rw [hx]; exact av
  · intro v
    rw [Subsingleton.elim v v₀]

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_ShortRows
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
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
@[reducible] noncomputable def ec27162_8072_1_1649 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170393600068157400646144396) ec27162_8072_1_1626

omit g in
@[reducible] noncomputable def ec27162_8072_1_1674 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170393600068157400646144396) ec27162_8072_1_1649

omit g in
@[reducible] noncomputable def ec27162_8072_1_1697 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170393600068157400646144396) ec27162_8072_1_1674

omit g in
@[reducible] noncomputable def ec27162_8072_1_4297 :
    (A D κ H c : Real) → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 170393600068157400646144396) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170393600068157400646144396) ec27162_8072_1_1626) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (T : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 170393600068157400646144396) ec27162_8072_1_1626 (ec27162_8072_1_3957 H c) (ec27162_8072_1_4295 A D κ H c B K S T)

omit g in
@[reducible] noncomputable def ec27162_8072_1_4298 :
    (A D κ H c : Real) → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 170393600068157400646144396) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170393600068157400646144396) ec27162_8072_1_1649) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (T : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 170393600068157400646144396) ec27162_8072_1_1649 (ec27162_8072_1_1343 B) (ec27162_8072_1_4297 A D κ H c B K S T)

omit g in
@[reducible] noncomputable def ec27162_8072_1_4300 :
    (A D κ H c : Real) → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 170393600068157400646144396) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170393600068157400646144396) ec27162_8072_1_1674) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (T : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 170393600068157400646144396) ec27162_8072_1_1674 (ec27162_8072_1_1410 B) (ec27162_8072_1_4298 A D κ H c B K S T)

omit g in
@[reducible] noncomputable def ec27162_8072_1_4304 :
    (A D κ H c : Real) → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (T : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 170393600068157400646144396) ec27162_8072_1_1697 (ec27162_8072_1_4300 A D κ H c B K S T)

omit g in
@[reducible] noncomputable def ec27162_8072_1_4372 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14724) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14724) ec27162_8072_1_162) :=
  fun (H K : Real) ↦ ec27162_8072_1_4028 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_4394 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18114612) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18114612) ec27162_8072_1_36) :=
  fun (H K : Real) ↦ ec27162_8072_1_4066 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_4422 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (H B : Real) ↦ ec27162_8072_1_4091 H B

omit g in
@[reducible] noncomputable def ec27162_8072_1_4431 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (H K : Real) ↦ ec27162_8072_1_3970 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_4433 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14724) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14724) ec27162_8072_1_84) :=
  fun (H K : Real) ↦ ec27162_8072_1_4113 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_4461 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 562949953421314000000003600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 562949953421314000000003600) ec27162_8072_1_52) :=
  fun (H B : Real) ↦ ec27162_8072_1_4017 H B

omit g in
@[reducible] noncomputable def ec27162_8072_1_4471 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (B T : Real) ↦ ec27162_8072_1_4254 B T

omit g in
@[reducible] noncomputable def ec27162_8072_1_4474 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 45035996273705080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45035996273705080) ec27162_8072_1_206) :=
  fun (H K : Real) ↦ ec27162_8072_1_4095 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_4477 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (H K : Real) ↦ ec27162_8072_1_4072 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_4488 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (H K : Real) ↦ ec27162_8072_1_4024 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_4490 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (H K : Real) ↦ ec27162_8072_1_4026 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_4508 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (H K : Real) ↦ ec27162_8072_1_3979 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_4510 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18114680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18114680) ec27162_8072_1_185) :=
  fun (H K : Real) ↦ ec27162_8072_1_4037 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_4511 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (H B : Real) ↦ ec27162_8072_1_4005 H B

omit g in
@[reducible] noncomputable def ec27162_8072_1_4520 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 45035996273705012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45035996273705012) ec27162_8072_1_6) :=
  fun (H K : Real) ↦ ec27162_8072_1_4105 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_4523 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (H K : Real) ↦ ec27162_8072_1_3986 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_4528 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3084) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3084) ec27162_8072_1_73) :=
  fun (H K : Real) ↦ ec27162_8072_1_4077 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_4529 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18114680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18114680) ec27162_8072_1_9) :=
  fun (H K : Real) ↦ ec27162_8072_1_4004 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_4534 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3084) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3084) ec27162_8072_1_201) :=
  fun (H K : Real) ↦ ec27162_8072_1_4016 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_4542 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (H K : Real) ↦ ec27162_8072_1_3988 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_4546 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (H K : Real) ↦ ec27162_8072_1_4002 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_4547 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (H K : Real) ↦ ec27162_8072_1_3992 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_4556 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) ec27162_8072_1_212) :=
  fun (B T : Real) ↦ ec27162_8072_1_4194 B T

omit g in
@[reducible] noncomputable def ec27162_8072_1_4557 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 45035996273705080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45035996273705080) ec27162_8072_1_27) :=
  fun (H K : Real) ↦ ec27162_8072_1_4089 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_4560 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (H K : Real) ↦ ec27162_8072_1_4096 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_4562 :
    Real → Real → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 562949953421314000000003600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 562949953421314000000003600) ec27162_8072_1_211) :=
  fun (H B : Real) (θ : Int) ↦ ec27162_8072_1_4144 H B θ

omit g in
@[reducible] noncomputable def ec27162_8072_1_4564 :
    Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4255844) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4255844) ec27162_8072_1_1126) :=
  fun (H c B : Real) ↦ ec27162_8072_1_4139 H c B

omit g in
@[reducible] noncomputable def ec27162_8072_1_4565 :
    Real → Real → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 562949953421314000000003600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 562949953421314000000003600) ec27162_8072_1_681) :=
  fun (H B : Real) (θ : Int) ↦ ec27162_8072_1_4136 H B θ

omit g in
@[reducible] noncomputable def ec27162_8072_1_4566 :
    Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4255844) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4255844) ec27162_8072_1_1202) :=
  fun (H c B : Real) ↦ ec27162_8072_1_4151 H c B

omit g in
@[reducible] noncomputable def ec27162_8072_1_4569 :
    Real → Real → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 562949953421314000000003600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 562949953421314000000003600) ec27162_8072_1_320) :=
  fun (H B : Real) (θ : Int) ↦ ec27162_8072_1_4142 H B θ

omit g in
@[reducible] noncomputable def ec27162_8072_1_4571 :
    Real → Real → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 562949953421314000000003600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 562949953421314000000003600) ec27162_8072_1_519) :=
  fun (H B : Real) (θ : Int) ↦ ec27162_8072_1_4148 H B θ

omit g in
@[reducible] noncomputable def ec27162_8072_1_4573 :
    Real → Real → Real → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 562949953421314000000003600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 562949953421314000000003600) ec27162_8072_1_817) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_4189 H B K θ

omit g in
@[reducible] noncomputable def ec27162_8072_1_4577 :
    Real → Real → Real → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 562949953421314000000003600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 562949953421314000000003600) ec27162_8072_1_1089) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_4170 H B K θ

omit g in
@[reducible] noncomputable def ec27162_8072_1_4581 :
    Real → Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 170393600068157400646144396) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170393600068157400646144396) ec27162_8072_1_1287) :=
  fun (H B K T : Real) ↦ ec27162_8072_1_4262 H B K T

omit g in
@[reducible] noncomputable def ec27162_8072_1_4584 :
    Real → Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4255844) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4255844) ec27162_8072_1_1288) :=
  fun (H c B T : Real) ↦ ec27162_8072_1_4261 H c B T

omit g in
@[reducible] noncomputable def ec27162_8072_1_4592 :
    Real → Real → Real → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 562949953421314000000003600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 562949953421314000000003600) ec27162_8072_1_968) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_4173 H B K θ

omit g in
@[reducible] noncomputable def ec27162_8072_1_4594 :
    Real → Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4255844) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4255844) ec27162_8072_1_1362) :=
  fun (H c B T : Real) ↦ ec27162_8072_1_4265 H c B T

omit g in
@[reducible] noncomputable def ec27162_8072_1_4595 :
    Real → Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4255844) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4255844) ec27162_8072_1_1333) :=
  fun (H c B T : Real) ↦ ec27162_8072_1_4264 H c B T

omit g in
@[reducible] noncomputable def ec27162_8072_1_4600 :
    Real → Real → Real → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_4156 H B K θ

omit g in
@[reducible] noncomputable def ec27162_8072_1_4607 :
    Real → Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4255844) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4255844) ec27162_8072_1_1262) :=
  fun (H c B T : Real) ↦ ec27162_8072_1_4248 H c B T

omit g in
@[reducible] noncomputable def ec27162_8072_1_4612 :
    Real → Real → Real → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 562949953421314000000003600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 562949953421314000000003600) ec27162_8072_1_1127) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_4185 H B K θ

omit g in
@[reducible] noncomputable def ec27162_8072_1_4620 :
    Real → Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4255844) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4255844) ec27162_8072_1_1425) :=
  fun (H c B T : Real) ↦ ec27162_8072_1_4267 H c B T

omit g in
@[reducible] noncomputable def ec27162_8072_1_4621 :
    (A D κ H c : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Real :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_4211 A D κ H c S

omit g in
@[reducible] noncomputable def ec27162_8072_1_4623 :
    (A D κ H c : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Real :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_4198 A D κ H c S

omit g in
@[reducible] noncomputable def ec27162_8072_1_4625 :
    (A D κ H c : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Real :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_4199 A D κ H c S

omit g in
@[reducible] noncomputable def ec27162_8072_1_4626 :
    (A D κ H c : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Real :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_4200 A D κ H c S

omit g in
@[reducible] noncomputable def ec27162_8072_1_4627 :
    (A D κ H c : Real) → (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) → @OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData.σ A D κ H c S → @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Vars' A D κ H c S :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_4207 A D κ H c S

omit g in
@[reducible] noncomputable def ec27162_8072_1_4628 :
    (A D κ H c : Real) → (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) → Sum.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S) (Sum.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S)) (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S))) → Sum.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData.σ A D κ H c S) (Sum.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S) (Sum.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S)) (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S)))) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_4213 A D κ H c S

omit g in
@[reducible] noncomputable def ec27162_8072_1_4629 :
    (A D κ H c : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Real :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_4206 A D κ H c S

omit g in
@[reducible] noncomputable def ec27162_8072_1_4630 :
    (A D κ H c : Real) → (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) → @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Vars A D κ H c S → Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Vars A D κ H c S) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_4205 A D κ H c S

omit g in
@[reducible] noncomputable def ec27162_8072_1_4631 :
    (A D κ H c : Real) → (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) → Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Vars A D κ H c S) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_4214 A D κ H c S

omit g in
@[reducible] noncomputable def ec27162_8072_1_4632 :
    (A D κ H c : Real) → (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) → @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S → Int :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_4196 A D κ H c S

omit g in
@[reducible] noncomputable def ec27162_8072_1_4633 :
    (A D κ H c : Real) → (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) → Sum.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S)) (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S)) → Sum.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S) (Sum.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S)) (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S))) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_4195 A D κ H c S

omit g in
@[reducible] noncomputable def ec27162_8072_1_4634 :
    (A D κ H c : Real) → (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) → (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Vars' A D κ H c S → Int) → (@OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData.σ A D κ H c S → @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Vars' A D κ H c S) → @OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData.σ A D κ H c S → Int :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_4203 A D κ H c S

omit g in
@[reducible] noncomputable def ec27162_8072_1_4635 :
    (A D κ H c : Real) → (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) → Matrix.{0, 0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S) Int → Int :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_4210 A D κ H c S

omit g in
@[reducible] noncomputable def ec27162_8072_1_4636 :
    (A D κ H c : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Real → Real :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_4208 A D κ H c S

omit g in
@[reducible] noncomputable def ec27162_8072_1_4638 :
    (A D κ H c : Real) → (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) → @OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData.σ A D κ H c S → Int :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_4212 A D κ H c S

omit g in
@[reducible] noncomputable def ec27162_8072_1_4639 :
    (A D κ H c : Real) → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Real :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_4222 A D κ H c B S

omit g in
@[reducible] noncomputable def ec27162_8072_1_4640 :
    (A D κ H c : Real) → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Real :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_4231 A D κ H c B S

omit g in
@[reducible] noncomputable def ec27162_8072_1_4642 :
    (A D κ H c : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Real → Real :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (T : Real) ↦ ec27162_8072_1_4247 A D κ H c S T

omit g in
@[reducible] noncomputable def ec27162_8072_1_4643 :
    (A D κ H c : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Real → Real :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (T : Real) ↦ ec27162_8072_1_4245 A D κ H c S T

omit g in
@[reducible] noncomputable def ec27162_8072_1_4644 :
    (A D κ H c : Real) → (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) → Int → (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S → Int) → (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S → @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S → Int) → (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S → @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S → Int) → @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Vars' A D κ H c S → Int :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (θ : Int) ↦ ec27162_8072_1_4226 A D κ H c S θ

omit g in
@[reducible] noncomputable def ec27162_8072_1_4645 :
    (A D κ H c : Real) → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Real :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_4217 A D κ H c B S

omit g in
@[reducible] noncomputable def ec27162_8072_1_4650 :
    (A D κ H c : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Int → Nat → Real :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (θ : Int) (L : Nat) ↦ ec27162_8072_1_4239 A D κ H c S θ L

omit g in
@[reducible] noncomputable def ec27162_8072_1_4652 :
    (A D κ H c : Real) → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Real → Real :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (T : Real) ↦ ec27162_8072_1_4251 A D κ H c B S T

omit g in
@[reducible] noncomputable def ec27162_8072_1_4653 :
    (A D κ H c : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Int → Nat → Int :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (θ : Int) (L : Nat) ↦ ec27162_8072_1_4234 A D κ H c S θ L

omit g in
@[reducible] noncomputable def ec27162_8072_1_4655 :
    (A D κ H c : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Int → Nat → Int → Int :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (θ : Int) (L : Nat) ↦ ec27162_8072_1_4244 A D κ H c S θ L

omit g in
@[reducible] noncomputable def ec27162_8072_1_4665 :
    (A D κ H c : Real) → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 170393600068157400646144396) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170393600068157400646144396) ec27162_8072_1_1330) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (T : Real) ↦ ec27162_8072_1_4266 A D κ H c B K S T

omit g in
@[reducible] noncomputable def ec27162_8072_1_4667 :
    (A D κ H c : Real) → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 170393600068157400646144396) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170393600068157400646144396) ec27162_8072_1_1649) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (T : Real) ↦ ec27162_8072_1_4298 A D κ H c B K S T

omit g in
@[reducible] noncomputable def ec27162_8072_1_4672 :
    (A D κ H c : Real) → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 170393600068157400646144396) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170393600068157400646144396) ec27162_8072_1_1423) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (T : Real) ↦ ec27162_8072_1_4289 A D κ H c B K S T

omit g in
@[reducible] noncomputable def ec27162_8072_1_4677 :
    (A D κ H c : Real) → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (T : Real) ↦ ec27162_8072_1_4304 A D κ H c B K S T

omit g in
@[reducible] noncomputable def ec27162_8072_1_4719 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3084) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3084) ec27162_8072_1_201) :=
  fun (H K : Real) ↦ ec27162_8072_1_4534 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_4730 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) ec27162_8072_1_212) :=
  fun (B T : Real) ↦ ec27162_8072_1_4556 B T

omit g in
@[reducible] noncomputable def ec27162_8072_1_4774 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 45035996273705080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45035996273705080) ec27162_8072_1_206) :=
  fun (H K : Real) ↦ ec27162_8072_1_4474 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_4788 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18114612) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18114612) ec27162_8072_1_36) :=
  fun (H K : Real) ↦ ec27162_8072_1_4394 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_4932 :
    (A D κ H c : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Real :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_4626 A D κ H c S

omit g in
@[reducible] noncomputable def ec27162_8072_1_4933 :
    (A D κ H c : Real) → (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) → @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Vars A D κ H c S → Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Vars A D κ H c S) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_4630 A D κ H c S

omit g in
@[reducible] noncomputable def ec27162_8072_1_4934 :
    (A D κ H c : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Real :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_4623 A D κ H c S

omit g in
@[reducible] noncomputable def ec27162_8072_1_4935 :
    (A D κ H c : Real) → (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) → @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S → Int :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_4632 A D κ H c S

omit g in
@[reducible] noncomputable def ec27162_8072_1_4936 :
    (A D κ H c : Real) → (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) → @OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData.σ A D κ H c S → Int :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_4638 A D κ H c S

omit g in
@[reducible] noncomputable def ec27162_8072_1_4937 :
    (A D κ H c : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Real :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_4625 A D κ H c S

omit g in
@[reducible] noncomputable def ec27162_8072_1_4938 :
    (A D κ H c : Real) → (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) → @OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData.σ A D κ H c S → @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Vars' A D κ H c S :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_4627 A D κ H c S

omit g in
@[reducible] noncomputable def ec27162_8072_1_4940 :
    (A D κ H c : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Real :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_4629 A D κ H c S

omit g in
@[reducible] noncomputable def ec27162_8072_1_4941 :
    (A D κ H c : Real) → (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) → (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Vars' A D κ H c S → Int) → (@OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData.σ A D κ H c S → @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Vars' A D κ H c S) → @OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData.σ A D κ H c S → Int :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_4634 A D κ H c S

omit g in
@[reducible] noncomputable def ec27162_8072_1_4942 :
    (A D κ H c : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Real → Real :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_4636 A D κ H c S

omit g in
@[reducible] noncomputable def ec27162_8072_1_4943 :
    (A D κ H c : Real) → (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) → Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Vars A D κ H c S) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_4631 A D κ H c S

omit g in
@[reducible] noncomputable def ec27162_8072_1_4944 :
    (A D κ H c : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Real :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_4621 A D κ H c S

omit g in
@[reducible] noncomputable def ec27162_8072_1_4945 :
    (A D κ H c : Real) → (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) → Sum.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S)) (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S)) → Sum.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S) (Sum.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S)) (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S))) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_4633 A D κ H c S

omit g in
@[reducible] noncomputable def ec27162_8072_1_4946 :
    (A D κ H c : Real) → (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) → Matrix.{0, 0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S) Int → Int :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_4635 A D κ H c S

omit g in
@[reducible] noncomputable def ec27162_8072_1_4947 :
    (A D κ H c : Real) → (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) → Sum.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S) (Sum.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S)) (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S))) → Sum.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData.σ A D κ H c S) (Sum.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S) (Sum.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S)) (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S)))) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_4628 A D κ H c S

omit g in
@[reducible] noncomputable def ec27162_8072_1_4949 :
    (A D κ H c : Real) → (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) → Int → (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S → Int) → (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S → @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S → Int) → (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S → @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S → Int) → @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Vars' A D κ H c S → Int :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (θ : Int) ↦ ec27162_8072_1_4644 A D κ H c S θ

omit g in
@[reducible] noncomputable def ec27162_8072_1_4951 :
    (A D κ H c : Real) → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Real :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_4645 A D κ H c B S

omit g in
@[reducible] noncomputable def ec27162_8072_1_4952 :
    (A D κ H c : Real) → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Real :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_4640 A D κ H c B S

omit g in
@[reducible] noncomputable def ec27162_8072_1_4953 :
    (A D κ H c : Real) → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Real :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_4639 A D κ H c B S

omit g in
@[reducible] noncomputable def ec27162_8072_1_4954 :
    (A D κ H c : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Real → Real :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (T : Real) ↦ ec27162_8072_1_4642 A D κ H c S T

omit g in
@[reducible] noncomputable def ec27162_8072_1_4955 :
    (A D κ H c : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Real → Real :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (T : Real) ↦ ec27162_8072_1_4643 A D κ H c S T

omit g in
@[reducible] noncomputable def ec27162_8072_1_4956 :
    (A D κ H c : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Int → Nat → Int :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (θ : Int) (L : Nat) ↦ ec27162_8072_1_4653 A D κ H c S θ L

omit g in
@[reducible] noncomputable def ec27162_8072_1_4961 :
    (A D κ H c : Real) → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Real → Real :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (T : Real) ↦ ec27162_8072_1_4652 A D κ H c B S T

omit g in
@[reducible] noncomputable def ec27162_8072_1_4963 :
    (A D κ H c : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Int → Nat → Int → Int :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (θ : Int) (L : Nat) ↦ ec27162_8072_1_4655 A D κ H c S θ L

omit g in
@[reducible] noncomputable def ec27162_8072_1_4967 :
    (A D κ H c : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Int → Nat → Real :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (θ : Int) (L : Nat) ↦ ec27162_8072_1_4650 A D κ H c S θ L

/-! ## Lift -/

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_FullProbeCertificate
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Certifying the full Taylor probes

Amplification gives the radius needed for the bounded-degree Vojta
power-splitting argument. The common jet is already a unit at the target.
-/

noncomputable section
namespace OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement

open OAI.NumberTheory.ABC.Witt MvPolynomial Filter Probe

variable (g : JetAgreement)

variable {ι : Type}

@[reducible] noncomputable def ec73979_3284_1_1583 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (ι : Type) → (ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) → ι → Nat → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp) → ZMod p :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ι : Type) (z : ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (star : ι) (T p : Nat) (hp : Fact (Nat.Prime p)) (U : @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp)) ↦ ec73979_3284_1_1454 g ι z star T p hp U

@[reducible] noncomputable def ec73979_3284_1_1584 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (ι : Type) → (ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) → ι → Nat → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp) → ZMod p :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ι : Type) (z : ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (star : ι) (T p : Nat) (hp : Fact (Nat.Prime p)) (U : @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp)) ↦ ec73979_3284_1_1455 g ι z star T p hp U

@[reducible] noncomputable def ec73979_3284_1_1585 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1477 g p

@[reducible] noncomputable def ec73979_3284_1_1587 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1492 g p

@[reducible] noncomputable def ec73979_3284_1_1589 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1483 g p

@[reducible] noncomputable def ec73979_3284_1_1590 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1498 g p

@[reducible] noncomputable def ec73979_3284_1_1592 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1460 g p

@[reducible] noncomputable def ec73979_3284_1_1593 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1474 g p

@[reducible] noncomputable def ec73979_3284_1_1596 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1469 g p

@[reducible] noncomputable def ec73979_3284_1_1600 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1461 g p

@[reducible] noncomputable def ec73979_3284_1_1601 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1475 g p

@[reducible] noncomputable def ec73979_3284_1_1602 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1504 g p

@[reducible] noncomputable def ec73979_3284_1_1603 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → FunLike.{1, 1, 1} (@AlgHom.{0, 0, 0} (ZMod p) (@ec73979_3284_1_506 g p (ec73979_3284_1_508 p)) (ZMod p) (ec73979_3284_1_508 p) (ec73979_3284_1_603 g p) (ec73979_3284_1_542 p) (ec73979_3284_1_617 g p) (ec73979_3284_1_541 p)) (@ec73979_3284_1_506 g p (ec73979_3284_1_508 p)) (ZMod p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1490 g p

@[reducible] noncomputable def ec73979_3284_1_1605 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1482 g p

@[reducible] noncomputable def ec73979_3284_1_1606 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → Nat → Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g)) → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1499 g p

@[reducible] noncomputable def ec73979_3284_1_1607 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec73979_3284_1_1491 g T

@[reducible] noncomputable def ec73979_3284_1_1608 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1478 g p

@[reducible] noncomputable def ec73979_3284_1_1609 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec73979_3284_1_1480 g T

@[reducible] noncomputable def ec73979_3284_1_1610 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → @ec73979_3284_1_580 g p (ZMod p) (ec73979_3284_1_508 p) (ec73979_3284_1_603 g p) (ec73979_3284_1_542 p) (ec73979_3284_1_617 g p) (ec73979_3284_1_541 p) → @ec73979_3284_1_506 g p (ec73979_3284_1_508 p) → ZMod p :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1505 g p

@[reducible] noncomputable def ec73979_3284_1_1611 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1464 g p

@[reducible] noncomputable def ec73979_3284_1_1612 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1484 g p

@[reducible] noncomputable def ec73979_3284_1_1613 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1503 g p

@[reducible] noncomputable def ec73979_3284_1_1614 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1502 g p

@[reducible] noncomputable def ec73979_3284_1_1615 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → @ec73979_3284_1_506 g p (ec73979_3284_1_508 p) → @ec73979_3284_1_506 g p (ec73979_3284_1_508 p) → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1470 g p

@[reducible] noncomputable def ec73979_3284_1_1616 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → @Algebra.{0, 0} (ZMod p) (@AddMonoidAlgebra.{0, 0} (ZMod p) (@ec73979_3284_1_115 g ec73979_3284_1_31) (ec73979_3284_1_542 p)) (ec73979_3284_1_508 p) (@AddMonoidAlgebra.semiring.{0, 0} (ZMod p) (@ec73979_3284_1_115 g ec73979_3284_1_31) (ec73979_3284_1_542 p) (ec73979_3284_1_130 g)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1501 g p

@[reducible] noncomputable def ec73979_3284_1_1618 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → (p : Nat) → [CommSemiring.{0} (ZMod p)] → Type :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ @ec73979_3284_1_1494 g p

@[reducible] noncomputable def ec73979_3284_1_1619 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → Nat → @ec73979_3284_1_115 g (@MulZeroClass.toZero.{0} Nat (@instMulZeroClassOfSemiring.{0} Nat Nat.instSemiring)) → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1458 g p

@[reducible] noncomputable def ec73979_3284_1_1620 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1486 g p

@[reducible] noncomputable def ec73979_3284_1_1622 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1497 g p

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_ProbeBounds
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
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

variable (T : ℕ)

@[reducible] noncomputable def ec24948_5651_1_925 :
    Nat :=
  ec24948_5651_1_71 ec24948_5651_1_920

@[reducible] noncomputable def ec24948_5651_1_1141 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 47952) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47952) ec24948_5651_1_529) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 47952) ec24948_5651_1_529 (ec24948_5651_1_169 g T) (ec24948_5651_1_1140 g T)

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_ProbeDimensions
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Probe dimensions

We need the logarithmic aspect ratio under control relative to the channel count,
and the dimensions polynomial (of arbitrary fixed growth rate) as functions of `T`.
-/

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement

open Real (log)
open Filter OAI.NumberTheory.Transcendence.PolyAction

variable (g : JetAgreement)

theorem ec4053_686_1_854 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_554 g T) (Nat.mul (Nat.succ (nat_lit 65535)) ec4053_686_1_331) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ ec4053_686_1_561 g T ec4053_686_1_331 Bool.false (nat_lit 65535) (ec4053_686_1_850 g T hT)

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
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

@[reducible] noncomputable def ec74239_1547_1_506 :
    Nat :=
  Nat.add ec74239_1547_1_383 ec74239_1547_1_313

@[reducible] noncomputable def ec74239_1547_1_565 :
    Nat :=
  Nat.add ec74239_1547_1_402 ec74239_1547_1_506

@[reducible] noncomputable def ec74239_1547_1_566 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 124)) ec74239_1547_1_565

@[reducible] noncomputable def ec74239_1547_1_618 :
    Nat :=
  Nat.add ec74239_1547_1_566 ec74239_1547_1_586

@[reducible] noncomputable def ec74239_1547_1_629 :
    Nat :=
  Nat.add ec74239_1547_1_598 ec74239_1547_1_607

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end


